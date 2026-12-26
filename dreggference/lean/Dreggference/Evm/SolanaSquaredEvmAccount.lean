-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.Weth9AccountKey
import Dreggference.Evm.Weth9Solana
import Dreggference.Evm.RecoverAgrees
import PanZk.Zkvm.CredentialGate
import PanZk.Zkvm.ShieldedPublicLiquidity

/-!
# An account with Ethereum's state, and one transaction over it, Solana's accounts and shielded notes

An account of a SolanaSquared ledger is a key, a commitment that only proofs under the key change, and balances that the kernel keeps. Here the commitment is
of an Ethereum state (`Terms.commit`: a chain's id, a token's contract, a count, the state's root), and the key's rule is that a leg is a batch of transfers of
the token (`EvmShown`). A registered batch carries the shape and exactly the SLCL bytes derived from it
(`admitWeth9_iff`). The terms pin the digest of those bytes. The kernel uses full digests, the step
ledger uses `stepName` for both the account key and each state commitment.

**What backs the token.** Its whole supply is the `reserve`'s at first. What comes to the account by a leg the reserve gives to holders, and what holders send back
to the reserve goes out by a leg. So the kernel's balance of the account is what its holders have in the token's storage, by `unit` base units each (`Backed`).

* `evm_leg_runs`: a leg that is accepted ran the token's deployed bytes in Jaune, transfer by transfer, from the state its commitment was of to the one it is of
  after. `EvmVkAccount.after`: and the holders are backed after it. `batch_moves` is why: no list of holders is richer after a transfer than all were.
* `atomic_svm_evm_pool5_exec_sound`: a transaction that the kernel accepts, with a leg of this account and one of a shielded account, and writes of Solana's
  accounts: what each side says is so, and of no asset is there more or less but what went to L1.
* `atomic_to_the_unit`: what a payer's token account on Solana lost by trjitt's program, with what the notes paid, is what the reserve gave to its holders and what went to L1.
* `one_refused_none_done`: with one side refused, or short, or not adding up, the kernel does nothing.
* `gated_note_is_a_credential_holders`: where the pool asks for a credential, the owner of the note that is spent named one that the door takes, in the memo that is its
  `DRGLINK/BUS/v1` port.
* `holder_leaves_alone`: a holder can exit a frozen vault with two trie paths and its own signature,
  whoever left before. The signed recipient gets all whole units. The theorem accounts for the
  remainder in base units, including when the balance is smaller than one ledger unit.
* `Example.atomic_three_substrate_witness`: a transaction with all three that the kernel runs, and three that are off by a unit.

**What these need.** `Checks` addresses the WETH9 circuit branch. The decoder must resolve that branch
to the checked registration and a verified proof must give a satisfying assignment of its circuit.
Direct MPT evidence is outside this premise. A hash that is broken is an
alternative of each theorem, at inputs that the statement names (`Broken`, `LeaveBroken`). A state is given with the claim, by whoever has it: a commitment
hides none, and who has lost the state has only the paths it kept.

**What these do not say.** The transfers are WETH9's: `Weth9.transfer_ran` is a theorem of those bytes, and an account of another token needs its own. A batch is the
token's frames and not whole transactions of Ethereum: who pays signs the leg (`Terms.message`), and there is no fee or nonce of Ethereum in it. That the notes a
shielded account has are covered over all its legs is `ShieldedPublicLiquidity.notes_always_covered`, and is not stated here. The rule by which a frozen vault pays is
of no program on Solana.
-/

namespace Dreggference.Evm.SolanaSquaredEvmAccount
open Jaune Dreggference.Finality
open Dreggference.Finality.History (Raw)
open Dreggference.Evm.Weth9 Dreggference.Evm.StateTrie Dreggference.Evm.TrieCircuit
open Dreggference.Evm.TrieKey Dreggference.Evm.TrieKeccak Dreggference.Evm.TrieAcct Dreggference.Evm.StateHolds
open Dreggference.Evm.Weth9BlockCircuit
open Dsig.Compiler.SlabKeccak (le8)
open PanZk.Zkvm
open PanZk.Zkvm.SolanaSquared (Digest L2State VkAccount Leg LegStatement SvmStatement Exec Backend Config net ofDeltas amounts native supply)
set_option autoImplicit false

/-! ## What moves between the reserve and the holders -/

/-- What `xs` hold together in the storage `S`. -/
def sumOf (S : U256 → U256) : List U256 → Nat
  | [] => 0
  | x :: xs => (S x).toNat + sumOf S xs

/-- The balance slots of `hs`. -/
def slotsOf (hs : List Address) : List U256 := hs.map fun a => balanceSlot a.toU256

/-- No list of holders has more than `T` in the storage `S`, however long it is. -/
def Within (S : U256 → U256) (T : Nat) : Prop :=
  T < 2 ^ 256 ∧ ∀ hs : List Address, (slotsOf hs).Nodup → sumOf S (slotsOf hs) ≤ T

/-- What a transfer takes out of the slot `r`, less what it puts there. -/
def outOf (r : U256) (t : Xfer) : Int :=
  (if t.a = r then (t.amt.toNat : Int) else 0) - (if t.b = r then (t.amt.toNat : Int) else 0)

/-- The same of transfers one after another. -/
def flowOf (r : U256) : List Xfer → Int
  | [] => 0
  | t :: ts => outOf r t + flowOf r ts

theorem debit_toNat (t : Xfer) (S : U256 → U256) (hf : t.amt.toNat ≤ (S t.a).toNat) (x : U256) :
    (t.debit S x).toNat + (if t.a = x then t.amt.toNat else 0) = (S x).toNat := by
  unfold Xfer.debit
  by_cases h : x = t.a
  · subst h
    rw [ite_eq_left rfl, ite_eq_left rfl, U256.toNat_sub_eq_of_le _ _ (U256.le_iff_toNat_le_toNat.mpr hf)]
    omega
  · rw [ite_eq_right h, ite_eq_right (Ne.symm h)]; rfl

theorem sum_debit (t : Xfer) (S : U256 → U256) (hf : t.amt.toNat ≤ (S t.a).toNat) :
    ∀ xs : List U256, xs.Nodup → sumOf (t.debit S) xs + (if t.a ∈ xs then t.amt.toNat else 0) = sumOf S xs
  | [], _ => by simp [sumOf]
  | x :: xs, h => by
    rw [List.nodup_cons] at h
    have ih := sum_debit t S hf xs h.2
    have hx := debit_toNat t S hf x
    simp only [sumOf, List.mem_cons]
    by_cases e : t.a = x
    · have : t.a ∉ xs := e ▸ h.1
      simp only [e, true_or, ite_true] at hx ⊢
      rw [e] at this
      simp only [e, this, ite_false] at ih
      omega
    · simp only [e, false_or, ite_false] at hx ⊢
      omega

theorem move_le (t : Xfer) (S : U256 → U256) (x : U256) :
    (t.move S x).toNat ≤ (t.debit S x).toNat + if t.b = x then t.amt.toNat else 0 := by
  unfold Xfer.move
  by_cases h : x = t.b
  · subst h
    rw [ite_eq_left rfl, ite_eq_left rfl, U256.toNat_add]
    exact Nat.mod_le _ _
  · rw [ite_eq_right h, ite_eq_right (Ne.symm h)]; exact Nat.le_refl _

theorem sum_move_le (t : Xfer) (S : U256 → U256) :
    ∀ xs : List U256, xs.Nodup → sumOf (t.move S) xs ≤ sumOf (t.debit S) xs + if t.b ∈ xs then t.amt.toNat else 0
  | [], _ => by simp [sumOf]
  | x :: xs, h => by
    rw [List.nodup_cons] at h
    have ih := sum_move_le t S xs h.2
    have hx := move_le t S x
    simp only [sumOf, List.mem_cons]
    by_cases e : t.b = x
    · have : t.b ∉ xs := e ▸ h.1
      simp only [e, true_or, ite_true] at hx ⊢
      rw [e] at this
      simp only [e, this, ite_false] at ih
      omega
    · simp only [e, false_or, ite_false] at hx ⊢
      omega

/-- A transfer makes no list of holders richer than all were. -/
theorem Within.move {t : Xfer} {S : U256 → U256} {T : Nat} (w : Within S T) (hf : t.amt.toNat ≤ (S t.a).toNat) :
    Within (t.move S) T := by
  refine ⟨w.1, fun hs nd => ?_⟩
  have m := sum_move_le t S _ nd
  have d := sum_debit t S hf _ nd
  by_cases ha : t.a ∈ slotsOf hs
  · rw [ite_eq_left ha] at d
    have := w.2 hs nd
    split at m <;> omega
  · rw [ite_eq_right ha] at d
    have := w.2 (t.src :: hs) (by simp only [slotsOf, List.map_cons, List.nodup_cons]; exact ⟨ha, nd⟩)
    simp only [slotsOf, List.map_cons, sumOf] at this
    change (S t.a).toNat + sumOf S (slotsOf hs) ≤ T at this
    split at m <;> omega

/-- What the reserve has after a transfer is what it had less what the transfer took out. Nothing wraps. -/
theorem move_reserve {t : Xfer} {S : U256 → U256} {T : Nat} (w : Within S T) (hf : t.amt.toNat ≤ (S t.a).toNat) (r : U256) :
    ((t.move S r).toNat : Int) = (S r).toNat - outOf r t := by
  have d := debit_toNat t S hf r
  unfold outOf Xfer.move
  by_cases hb : r = t.b
  · subst hb
    have small : (t.debit S t.b).toNat + t.amt.toNat < 2 ^ 256 := by
      by_cases hab : t.a = t.b
      · rw [ite_eq_left hab] at d
        rw [d]; exact U256.toNat_lt _
      · rw [ite_eq_right hab] at d
        have := w.2 [t.src, t.dst] (by
          simp only [slotsOf, List.map_cons, List.map_nil, List.nodup_cons, List.mem_singleton, List.not_mem_nil,
            not_false_eq_true, List.nodup_nil, and_true]
          exact hab)
        simp only [slotsOf, List.map_cons, List.map_nil, sumOf] at this
        change (S t.a).toNat + ((S t.b).toNat + 0) ≤ T at this
        have := w.1
        omega
    have e : (t.debit S t.b + t.amt).toNat = (t.debit S t.b).toNat + t.amt.toNat := by
      rw [U256.toNat_add]; exact Nat.mod_eq_of_lt small
    rw [ite_eq_left rfl, e, ite_eq_left rfl]
    split at d <;> rename_i c <;> simp only [c, ite_true, ite_false] <;> omega
  · rw [ite_eq_right hb, ite_eq_right (Ne.symm hb)]
    split at d <;> rename_i c <;> simp only [c, ite_true, ite_false] <;> omega

/-- **A batch moves the reserve by its flow**, and no holders have more together than before. -/
theorem batch_moves {S S' : U256 → U256} {ts : List Xfer} (b : Batch S ts S') {T : Nat} (w : Within S T) (r : U256) :
    Within S' T ∧ ((S' r).toNat : Int) = (S r).toNat - flowOf r ts := by
  induction b with
  | nil S => exact ⟨w, by simp [flowOf]⟩
  | cons hf _ _ ih =>
    obtain ⟨w', e⟩ := ih (w.move hf)
    refine ⟨w', ?_⟩
    rw [e, move_reserve w hf r]
    simp only [flowOf]; omega

/-- **The holders are covered.** The storage holds no more than `T` together, and the reserve with what the ledger keeps for the account
(`unit` base units each) is no less: so what holders other than the reserve have is what the ledger keeps, or less. -/
structure Backed (r : U256) (unit : Nat) (S : U256 → U256) (kept : Int) (T : Nat) : Prop where
  within : Within S T
  covers : (T : Int) ≤ (S r).toNat + unit * kept

theorem Backed.holders {reserve : Address} {unit : Nat} {S : U256 → U256} {kept : Int} {T : Nat}
    (b : Backed (balanceSlot reserve.toU256) unit S kept T) (hs : List Address) (nd : (slotsOf hs).Nodup)
    (away : balanceSlot reserve.toU256 ∉ slotsOf hs) : (sumOf S (slotsOf hs) : Int) ≤ unit * kept := by
  have := b.within.2 (reserve :: hs) (by simp only [slotsOf, List.map_cons, List.nodup_cons]; exact ⟨away, nd⟩)
  simp only [slotsOf, List.map_cons, sumOf] at this
  have c := b.covers
  simp only [slotsOf]
  omega

/-- A token whose whole supply is the reserve's is backed by nothing. -/
theorem backed_at_first {reserve : Address} {unit : Nat} {S : U256 → U256}
    (only : ∀ x, x ≠ balanceSlot reserve.toU256 → S x = 0) :
    Backed (balanceSlot reserve.toU256) unit S 0 (S (balanceSlot reserve.toU256)).toNat := by
  have key : ∀ xs : List U256, xs.Nodup →
      sumOf S xs = if balanceSlot reserve.toU256 ∈ xs then (S (balanceSlot reserve.toU256)).toNat else 0 := by
    intro xs
    induction xs with
    | nil => intro _; rfl
    | cons x xs ih =>
      intro h
      rw [List.nodup_cons] at h
      simp only [sumOf, ih h.2, List.mem_cons]
      by_cases e : balanceSlot reserve.toU256 = x
      · subst e
        simp only [h.1, ite_false, true_or, ite_true, Nat.add_zero]
      · rw [only x (Ne.symm e)]
        simp only [e, false_or]
        exact Nat.zero_add _
  refine ⟨⟨U256.toNat_lt _, fun hs nd => ?_⟩, by simp⟩
  rw [key _ nd]; split <;> omega

/-! ## The posted words name one batch -/

/-- What the digest of `q` chunks of `f` hashes. -/
def postedSeen (q : Nat) (f : Nat → BitVec 64) : List Raw :=
  ((List.range q).flatMap fun i => kec ((List.range chunkLen).flatMap fun j => le8 (f (chunkLen * i + j)))) ::
    (List.range q).map fun i => (List.range chunkLen).flatMap fun j => le8 (f (chunkLen * i + j))

theorem pieces_length {α : Type} (u : Nat → List α) (L : Nat) (hu : ∀ i, (u i).length = L) :
    ∀ q, ((List.range q).flatMap u).length = L * q
  | 0 => rfl
  | q + 1 => by
    rw [List.range_succ, List.flatMap_append, List.length_append, pieces_length u L hu q]
    simp [hu, Nat.mul_succ]

/-- Two rows of pieces of one length are equal piece by piece. -/
theorem pieces_inj {α : Type} (u v : Nat → List α) (L : Nat) (hu : ∀ i, (u i).length = L) (hv : ∀ i, (v i).length = L) :
    ∀ q, (List.range q).flatMap u = (List.range q).flatMap v → ∀ i < q, u i = v i
  | 0, _, _, h => absurd h (Nat.not_lt_zero _)
  | q + 1, h, i, hi => by
    rw [List.range_succ, List.flatMap_append, List.flatMap_append] at h
    obtain ⟨h1, h2⟩ := List.append_inj h (by rw [pieces_length u L hu, pieces_length v L hv])
    by_cases e : i = q
    · subst e; simpa using h2
    · exact pieces_inj u v L hu hv q h1 i (by omega)

theorem chunk_length (f : Nat → BitVec 64) (i : Nat) :
    ((List.range chunkLen).flatMap fun j => le8 (f (chunkLen * i + j))).length = 8 * chunkLen :=
  pieces_length _ 8 (fun _ => rfl) _

/-- **A digest is of one list of words**, or two of the byte strings hashed for the two have one digest. -/
theorem digestOf_inj {Q : List Raw} (nb : ¬ Clash Q) {q q' : Nat} {f g : Nat → BitVec 64} (hf : ∀ x ∈ postedSeen q f, x ∈ Q)
    (hg : ∀ x ∈ postedSeen q' g, x ∈ Q) (h : digestOf q f = digestOf q' g) :
    q = q' ∧ ∀ k < chunkLen * q, f k = g k := by
  have top := kec_inj_in nb (hf _ (List.mem_cons_self ..)) (hg _ (List.mem_cons_self ..)) h
  have hq : q = q' := by
    have := congrArg List.length top
    rw [pieces_length _ 32 (fun _ => kec_length _), pieces_length _ 32 (fun _ => kec_length _)] at this
    omega
  subst hq
  refine ⟨rfl, fun k hk => ?_⟩
  have hi : k / chunkLen < q := Nat.div_lt_of_lt_mul hk
  have e := pieces_inj _ _ 32 (fun _ => kec_length _) (fun _ => kec_length _) q top _ hi
  have c := kec_inj_in nb (hf _ (List.mem_cons_of_mem _ (List.mem_map.2 ⟨_, List.mem_range.2 hi, rfl⟩)))
    (hg _ (List.mem_cons_of_mem _ (List.mem_map.2 ⟨_, List.mem_range.2 hi, rfl⟩))) e
  have w := pieces_inj _ _ 8 (fun _ => rfl) (fun _ => rfl) chunkLen c (k % chunkLen) (Nat.mod_lt _ (by decide))
  have := Sym.le8_inj w
  rwa [Nat.div_add_mod] at this

/-- What a receiver reads of the posted words: a batch, whose transfers name its holders. -/
structure Read (g : Nat → BitVec 64) (m n : Nat) : Prop where
  posted : Posted g m n
  named : ∀ i < n, (g (1 + 3 * m + 5 * i)).toNat % 2 ^ 32 < m ∧ (g (1 + 3 * m + 5 * i)).toNat / 2 ^ 32 < m

theorem batchLen_le (m n : Nat) : batchLen m n ≤ chunkLen * chunksOf m n := by
  unfold chunksOf chunkLen; omega

/-- **The batch that the circuit is of is the one that the receiver reads.** -/
theorem read_is_proved {Q : List Raw} (nb : ¬ Clash Q) {f g : Nat → BitVec 64} {m n m' n' : Nat} (hp : Posted f m n) (hr : Read g m' n')
    (hf : ∀ x ∈ postedSeen (chunksOf m n) f, x ∈ Q) (hg : ∀ x ∈ postedSeen (chunksOf m' n') g, x ∈ Q)
    (h : digestOf (chunksOf m n) f = digestOf (chunksOf m' n') g) : xfers f m n = xfers g m' n' := by
  obtain ⟨-, same⟩ := digestOf_inj nb hf hg h
  have lt : ∀ k < batchLen m n, f k = g k := fun k hk => same k (Nat.lt_of_lt_of_le hk (batchLen_le m n))
  have h0 := lt 0 (by unfold batchLen; omega)
  rw [hp.header, hr.posted.header] at h0
  have h0 := congrArg BitVec.toNat h0
  obtain ⟨m1, n1⟩ := hp.small
  obtain ⟨m2, n2⟩ := hr.posted.small
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h0
  have hm : m = m' := by omega
  have hn : n = n' := by omega
  subst hm; subst hn
  refine List.map_congr_left fun i hi => ?_
  have hi : i < n := by simpa using (List.mem_range'_1.1 hi).2
  have hold : ∀ j < m, holder f j = holder g j := fun j hj => by
    unfold holder holderWord
    rw [lt _ (by unfold batchLen; omega), lt _ (by unfold batchLen; omega), lt _ (by unfold batchLen; omega)]
  obtain ⟨a, b⟩ := hr.named i hi
  unfold xfer
  simp only
  rw [lt (1 + 3 * m + 5 * i) (by unfold batchLen; omega), lt (1 + 3 * m + 5 * i + 1) (by unfold batchLen; omega),
    lt (1 + 3 * m + 5 * i + 2) (by unfold batchLen; omega), lt (1 + 3 * m + 5 * i + 3) (by unfold batchLen; omega),
    lt (1 + 3 * m + 5 * i + 4) (by unfold batchLen; omega), hold _ a, hold _ b]

/-! ## The nodes of one path -/

/-- A subtree beside a path: its digest, or itself where its parent holds its bytes. -/
def aside (t : Node) : Node := if t.inner = true ∧ 32 ≤ t.enc.length then .stub (rlpBytes (kec t.enc)) else t

mutual
/-- A trie with nothing opened but the path of a key. -/
def pathOf : Node → List Nat → Node
  | .ext p c, k => .ext p (if p.isPrefixOf k then pathOf c (k.drop p.length) else aside c)
  | .branch cs, n :: k => .branch (pathOfKids cs n k)
  | t, _ => t
def pathOfKids : List Node → Nat → List Nat → List Node
  | [], _, _ => []
  | c :: cs, 0, k => pathOf c k :: cs.map aside
  | c :: cs, n + 1, k => aside c :: pathOfKids cs n k
end

theorem aside_empty : aside .empty = .empty := by simp [aside, Node.inner]

theorem aside_map_getD (cs : List Node) (i : Nat) : (cs.map aside).getD i .empty = aside (cs.getD i .empty) := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases cs[i]? <;> simp [aside_empty]

theorem pathOfKids_length : ∀ (cs : List Node) (n : Nat) (k : List Nat), (pathOfKids cs n k).length = cs.length
  | [], _, _ => by simp [pathOfKids]
  | c :: cs, 0, k => by simp [pathOfKids]
  | c :: cs, n + 1, k => by simp [pathOfKids, pathOfKids_length cs n k]

theorem pathOfKids_getD : ∀ (cs : List Node) (n : Nat) (k : List Nat) (i : Nat),
    (pathOfKids cs n k).getD i .empty = if i = n then pathOf (cs.getD i .empty) k else aside (cs.getD i .empty)
  | [], n, k, i => by simp [pathOfKids, aside_empty, pathOf]
  | c :: cs, 0, k, 0 => by simp [pathOfKids]
  | c :: cs, 0, k, i + 1 => by
    have := aside_map_getD cs i
    simp only [pathOfKids, List.getD_cons_succ, this]; simp
  | c :: cs, n + 1, k, 0 => by simp [pathOfKids]
  | c :: cs, n + 1, k, i + 1 => by
    simp only [pathOfKids, List.getD_cons_succ, pathOfKids_getD cs n k i, Nat.add_right_cancel_iff]

theorem wf_refl {t : Node} (h : Wf false t) : Refines t t := by
  generalize hs : false = s at h
  induction h with
  | empty => exact .empty
  | stub => cases hs
  | leaf => exact .leaf _ _
  | ext _ _ _ ih => exact .ext _ (ih hs)
  | branch _ _ ih => exact .branch rfl fun i => ih i hs

theorem wf_opened {t : Node} (h : Wf false t) : Wf true t := by
  generalize hs : false = s at h
  induction h with
  | empty => exact .empty _
  | stub => cases hs
  | leaf a b c => exact .leaf a b c
  | ext a b _ ih => exact .ext a b (ih hs)
  | branch l _ ih => exact .branch l fun i => ih i hs

theorem aside_refines {t : Node} (h : Wf false t) : Refines (aside t) t := by
  unfold aside
  split
  · rename_i c
    refine .stub ?_ ?_ ?_
    · cases t <;> simp_all [Node.inner, Node.isEmpty]
    · intro r e; subst e; simp [Node.inner] at c
    · rw [childRef_inner c.1]
      unfold refOf
      rw [ite_eq_right (by omega)]
  · exact wf_refl h

theorem aside_wf {t : Node} (h : Wf false t) : Wf true (aside t) := by
  unfold aside
  split
  · exact .stub (kec_length _)
  · exact wf_opened h

/-- **A path is the trie with subtrees left out**, so it has the trie's root. -/
theorem pathOf_refines {t : Node} (h : Wf false t) : ∀ k, Refines (pathOf t k) t := by
  generalize hs : false = s at h
  induction h with
  | empty => intro k; simp only [pathOf]; exact .empty
  | stub => cases hs
  | leaf => intro k; simp only [pathOf]; exact .leaf _ _
  | @ext s p c _ _ hc ih =>
    intro k
    simp only [pathOf]
    subst hs
    refine .ext _ ?_
    split
    · exact ih rfl _
    · exact aside_refines hc
  | @branch s cs _ hcs ih =>
    intro k
    subst hs
    cases k with
    | nil => simp only [pathOf]; exact .branch rfl fun i => wf_refl (hcs i)
    | cons n k =>
      simp only [pathOf]
      refine .branch (pathOfKids_length ..) fun i => ?_
      rw [pathOfKids_getD]
      split
      · exact ih i rfl k
      · exact aside_refines (hcs i)

theorem pathOf_wf {t : Node} (h : Wf false t) : ∀ k, Wf true (pathOf t k) := by
  generalize hs : false = s at h
  induction h with
  | empty => intro k; simp only [pathOf]; exact .empty _
  | stub => cases hs
  | leaf a b c => intro k; simp only [pathOf]; exact .leaf a b c
  | @ext s p c a b hc ih =>
    intro k
    simp only [pathOf]
    subst hs
    refine .ext a b ?_
    split
    · exact ih rfl _
    · exact aside_wf hc
  | @branch s cs l hcs ih =>
    intro k
    subst hs
    cases k with
    | nil => simp only [pathOf]; exact .branch l fun i => wf_opened (hcs i)
    | cons n k =>
      simp only [pathOf]
      refine .branch ((pathOfKids_length ..).trans l) fun i => ?_
      rw [pathOfKids_getD]
      split
      · exact ih i rfl k
      · exact aside_wf (hcs i)

/-- **A path reads its key as the trie does.** -/
theorem pathOf_get {t : Node} (h : Wf false t) : ∀ k, (pathOf t k).get k = t.get k := by
  generalize hs : false = s at h
  induction h with
  | empty => intro k; simp only [pathOf]
  | stub => cases hs
  | leaf => intro k; simp only [pathOf]
  | @ext s p c _ _ _ ih =>
    intro k
    simp only [pathOf, Node.get]
    split
    · exact ih hs _
    · rfl
  | @branch s cs _ _ ih =>
    intro k
    cases k with
    | nil => simp only [pathOf]
    | cons n k =>
      simp only [pathOf, Node.get, getKids_eq, pathOfKids_getD, ite_true]
      exact ih n hs k

theorem pathOf_open {t : Node} (h : Wf false t) (k : List Nat) : (pathOf t k).isStub = false := by
  cases h with
  | empty => simp only [pathOf]; rfl
  | leaf => simp only [pathOf]; rfl
  | ext => simp only [pathOf]; rfl
  | branch => cases k <;> simp only [pathOf] <;> rfl

theorem pathOf_root {t : Node} (h : Wf false t) (k : List Nat) : rootOf (pathOf t k) = rootOf t := by
  unfold rootOf
  rw [(refines_enc (pathOf_refines h k)).2 (pathOf_open h k)]

/-! ## The account: its key and its commitment -/

/-- The reserve's balance slot. -/
def Terms.slot (K : Terms) : U256 := balanceSlot K.reserve.toU256

/-- `"DRGEVMMV/v1"`. -/
def moveTag : List UInt8 := [0x44, 0x52, 0x47, 0x45, 0x56, 0x4D, 0x4D, 0x56, 0x2F, 0x76, 0x31]
/-- `"DRGEVMXT/v1"`. -/
def exitTag : List UInt8 := [0x44, 0x52, 0x47, 0x45, 0x56, 0x4D, 0x58, 0x54, 0x2F, 0x76, 0x31]

theorem address_length (a : Address) : a.toBytes.length = 20 := rfl

/-- **An opening names one chain, one contract, one count and one root.** -/
theorem opening_inj {K K' : Terms} {r r' : Raw} {q q' : BitVec 64} (h : K.opening r q = K'.opening r' q') :
    K.chain = K'.chain ∧ K.token = K'.token ∧ q = q' ∧ r = r' := by
  unfold Terms.opening at h
  have h := List.append_cancel_left h
  obtain ⟨h1, h⟩ := List.append_inj h rfl
  obtain ⟨h2, h⟩ := List.append_inj h (by rw [address_length, address_length])
  obtain ⟨h3, h4⟩ := List.append_inj h rfl
  exact ⟨Sym.le8_inj h1, address_eq_of_bytes h2, Sym.le8_inj h3, h4⟩

open SolanaSquared.Book (wide nar Narrow narrow_wide wide_inj nar_wide) in
theorem stepName_spec (d : Digest) :
    Narrow (stepName d) ∧ nar (stepName d) = nar d ∧
    (stepName d = d ↔ Narrow d) ∧ ∀ e, stepName d = stepName e ↔ nar d = nar e :=
  ⟨narrow_wide _, nar_wide _, eq_comm, fun _ => ⟨wide_inj, congrArg wide⟩⟩

/-- A collision among the two openings is measured at the width used by the ledger. -/
abbrev SpongeClash (Q : List (List UInt8)) (name : Digest → Digest := id) : Prop :=
  Dsig.CollisionIn (name ∘ sponge) Q

/-- Equality of projected commitments only gives equality of *projected* hashes.
The exception names exactly the two hash inputs. -/
theorem named_commit_inj {name : Digest → Digest} {K : Terms} {r r' : Raw} {q q' : BitVec 64}
    (h : name (K.commit r q) = name (K.commit r' q')) :
    (q = q' ∧ r = r') ∨ SpongeClash [K.opening r q, K.opening r' q'] name := by
  by_cases e : K.opening r q = K.opening r' q'
  · exact .inl (opening_inj e).2.2
  · exact .inr (.intro (List.mem_cons_self ..) (List.mem_cons_of_mem _ (List.mem_cons_self ..)) e h)

/-- One commitment is of one root and one count, or the two openings collide. -/
theorem commit_inj {K : Terms} {r r' : Raw} {q q' : BitVec 64} (h : K.commit r q = K.commit r' q') :
    (q = q' ∧ r = r') ∨ SpongeClash [K.opening r q, K.opening r' q'] :=
  named_commit_inj (name := id) h

/-! ## What a leg of the account shows -/

/-- What whoever pays out of its own balance signs: the leg, with all that it moves. -/
def Terms.message (K : Terms) (key tx : Digest) (nonce : Nat) (moved : BitVec 64) (batch : Raw) : Raw :=
  moveTag ++ (le8 K.chain ++ (K.token.toBytes ++ (key.toLeBytes ++ (tx.toLeBytes ++ (le8 (BitVec.ofNat 64 nonce) ++ (le8 moved ++ batch))))))

/-- **A signature is for one leg**: of one account, in one transaction, at one count, of one batch that moves one amount. -/
theorem message_inj {K K' : Terms} {k k' t t' : Digest} {n n' : Nat} {d d' : BitVec 64} {b b' : Raw}
    (hn : n < 2 ^ 64) (hn' : n' < 2 ^ 64)
    (h : K.message k t n d b = K'.message k' t' n' d' b') :
    K.chain = K'.chain ∧ K.token = K'.token ∧ k = k' ∧ t = t' ∧ n = n' ∧ d = d' ∧ b = b' := by
  unfold Terms.message at h
  have h := List.append_cancel_left h
  obtain ⟨h1, h⟩ := List.append_inj h rfl
  obtain ⟨h2, h⟩ := List.append_inj h (by rw [address_length, address_length])
  obtain ⟨h3, h⟩ := List.append_inj h (by simp)
  obtain ⟨h4, h⟩ := List.append_inj h (by simp)
  obtain ⟨h5, h⟩ := List.append_inj h rfl
  obtain ⟨h6, h⟩ := List.append_inj h rfl
  have count := congrArg BitVec.toNat (Sym.le8_inj h5)
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn, Nat.mod_eq_of_lt hn'] at count
  exact ⟨Sym.le8_inj h1, address_eq_of_bytes h2, Dsig.Digest50.toLeBytes_inj h3, Dsig.Digest50.toLeBytes_inj h4,
    count, Sym.le8_inj h6, h⟩

/-- A secp256k1 signature on the Keccak-256 of `m` recovers to the address `a`, as Ethereum's `ecrecover` does. -/
def SignedBy (m : Raw) (a : Address) : Prop := ∃ v r s, secp256k1.recover (Bytes.keccak m) v r s = some a

theorem admitWeth9_iff {shape slcl : ByteArray} {c : Dsig.Compiler.SlabCall.Circuit} :
    admitWeth9 shape slcl = .ok c ↔ batchKey shape = .ok c ∧ Dsig.Compiler.SlabCall.encode c = slcl := by
  unfold admitWeth9
  cases h : batchKey shape with
  | error e =>
    constructor
    · intro he; cases he
    · rintro ⟨he, _⟩; cases he
  | ok a =>
    simp only [bind, Except.bind, Except.ok.injEq]
    constructor
    · split
      · next eq =>
        intro he
        obtain rfl := Except.ok.inj he
        exact ⟨rfl, eq⟩
      · intro he; cases he
    · rintro ⟨rfl, eq⟩
      rw [if_pos eq]
      rfl

/-- `Weth9BatchEmit` writes the received shape and the encoding of `batchOf P L`.
That pair is admitted with the same circuit. -/
theorem admitWeth9_emitted {shape : ByteArray} {P : Plan} {L : List NodeTmpl.Entry}
    (hr : receive shape = .ok (P, L)) :
    admitWeth9 shape (Dsig.Compiler.SlabCall.encode (batchOf P L)) = .ok (batchOf P L) := by
  apply admitWeth9_iff.mpr
  exact ⟨by rw [batchKey, hr]; rfl, rfl⟩

/-- Changing the SLCL while keeping this shape cannot admit any circuit. -/
theorem admitWeth9_mismatch {shape slcl : ByteArray} {P : Plan} {L : List NodeTmpl.Entry}
    (hr : receive shape = .ok (P, L)) (bad : Dsig.Compiler.SlabCall.encode (batchOf P L) ≠ slcl)
    (c : Dsig.Compiler.SlabCall.Circuit) : admitWeth9 shape slcl ≠ .ok c := by
  intro h
  obtain ⟨key, bytes⟩ := admitWeth9_iff.mp h
  have derived := (admitWeth9_iff.mp (admitWeth9_emitted hr)).1
  rw [Except.ok.inj (key.symm.trans derived)] at bytes
  exact bad bytes

/-- A registration carries the checked correspondence of the .key and .slcl files.
This check is independent of a leg's public input and proof. -/
structure RegisteredBatch where
  shape : ByteArray
  slcl : ByteArray
  circuit : Dsig.Compiler.SlabCall.Circuit
  checked : admitWeth9 shape slcl = .ok circuit

/-- The registration resolved for this proof, its public words, the count of batches before,
and the posted words of `n` transfers among `m` holders. -/
structure EvmLeg extends RegisteredBatch where
  pub : List (BitVec 64)
  seq : BitVec 64
  posted : Nat → BitVec 64
  m : Nat
  n : Nat

def EvmLeg.transfers (x : EvmLeg) : List Xfer := xfers x.posted x.m x.n

/-- **What the key's verifier checks.** The circuit is the one it computes from the shape, and has a satisfying assignment for the public words;
these are the two roots, the terms' token and the posted words' digest; the commitments open to the roots; the ledger's balance moves by what the
reserve gave out; and whoever pays, but for the reserve, signed the leg. -/
structure EvmShown (K : Terms) (st : LegStatement) (x : EvmLeg) (name : Digest → Digest := id) : Prop where
  nonceFits : st.nonce < 2 ^ 64
  pinned : K.circuit = some (circuitDigest x.slcl)
  sat : ∃ w, x.circuit.Sat x.pub w
  token : Sym.pubNat x.pub 2 = K.token.toNat
  batch : digestOf (chunksOf x.m x.n) x.posted = pubBytes x.pub 3
  read : Read x.posted x.m x.n
  before : st.before = name (K.commit (pubBytes x.pub 0) x.seq)
  after : st.after = name (K.commit (pubBytes x.pub 1) (x.seq + 1#64))
  moved : ∃ d : BitVec 64, st.deltas = [⟨K.asset, d⟩] ∧ K.unit * d.toInt = flowOf K.slot x.transfers ∧
    ∀ t ∈ x.transfers, t.a ≠ K.slot → SignedBy (K.message st.key st.tx st.nonce d (pubBytes x.pub 3)) t.src

/-- An account with no circuit pin cannot take the WETH9 circuit branch. The direct MPT
check is independent of the registered batch table. -/
theorem no_batch_without_pin {name : Digest → Digest} {K : Terms} {st : LegStatement} {x : EvmLeg}
    (hp : K.circuit = none) : ¬ EvmShown K st x name := by
  intro h
  cases hp.symm.trans h.pinned

/-- The pinned bytes encode the very plan and lanes the receiver checked. The satisfying
assignment is for that same circuit. The pin remains full-width even on the step ledger. -/
theorem EvmShown.provenance {name : Digest → Digest} {K : Terms} {st : LegStatement} {x : EvmLeg}
    (h : EvmShown K st x name) :
    ∃ P L, receive x.shape = .ok (P, L) ∧ P.ok = true ∧ L = P.B.lanes ∧
      x.circuit = batchOf P L ∧ Dsig.Compiler.SlabCall.encode (batchOf P L) = x.slcl ∧
      K.circuit = some (circuitDigest (Dsig.Compiler.SlabCall.encode (batchOf P L))) ∧
      ∃ w, (batchOf P L).Sat x.pub w := by
  obtain ⟨keyed, bytes⟩ := admitWeth9_iff.mp x.checked
  obtain ⟨P, L, hr, hc⟩ := batchKey_ok keyed
  obtain ⟨hok, hl⟩ := receive_ok hr
  rw [hc] at bytes
  exact ⟨P, L, hr, hok, hl, hc, bytes, by rw [bytes, h.pinned], by rw [← hc]; exact h.sat⟩

/-- The openings that a leg's assignment spells: the trees of the shape the verifier computed, under the root before (`Weth9BlockCircuit.batch_state`). -/
def Spelled (x : EvmLeg) (w f : Nat → BitVec 64) (m n : Nat) (Lg : List BlockTrie.AcctLog) (Pb Pa : Node) : Prop :=
  ∃ P L, receive x.shape = .ok (P, L) ∧ x.circuit = batchOf P L ∧ x.circuit.Sat x.pub w ∧
    f = postedOf w L ∧ m = P.m ∧ n = P.n ∧
    Lg = P.B.openLog w ∧ Pb = P.B.openB w ∧ Pa = P.B.openA w ∧
    Posted f m n ∧ digestOf (chunksOf m n) f = pubBytes x.pub 3 ∧ x.pub.getD 16 0 = BitVec.ofNat 64 n ∧
    BlockTrie.Opened (pubBytes x.pub 0) Pb Lg ∧ BlockTrie.Closed Pb Pa Lg ∧
    rootOf Pa = pubBytes x.pub 1 ∧ P.B.Spells Lg Pb Pa

/-- What is hashed with Keccak-256 when a leg is read against the state `S`. -/
def stepSeen (K : Terms) (x : EvmLeg) (S : State) (f : Nat → BitVec 64) (m n : Nat) (Lg : List BlockTrie.AcctLog) (Pb : Node) : List Raw :=
  (stateBytes S ++ stateBytes (runs K.token (xfers f m n) S) ++ batchSeen Lg Pb (stateTrie S) S (runs K.token (xfers f m n) S)) ++
    (postedSeen (chunksOf m n) f ++ postedSeen (chunksOf x.m x.n) x.posted)

/-- **A hash is broken, at inputs that are named**: the openings of the commitment by the state `S` and by the leg have one digest, or two of the byte
strings that Keccak-256 was given do. -/
def Broken (K : Terms) (x : EvmLeg) (S : State) (q : BitVec 64) (name : Digest → Digest := id) : Prop :=
  ∃ w f m n Lg Pb Pa, Spelled x w f m n Lg Pb Pa ∧
    (SpongeClash [K.opening (rootOf (stateTrie S)) q, K.opening (pubBytes x.pub 0) x.seq] name ∨
      Clash (stepSeen K x S f m n Lg Pb))

/-- **A leg that is accepted is a run of the token's code.** For the state `S` that the commitment before is of: the account at the terms' address has
WETH9's deployed bytes; the posted transfers run them to success, each on the storage that the one before left; and the commitment after is of
the trie Ethereum builds of the state with the storage so moved, everything else as it was. Or a hash is broken. -/
theorem evm_leg_runs {name : Digest → Digest} {K : Terms} {st : LegStatement} {x : EvmLeg} (h : EvmShown K st x name)
    {S : State} {q : BitVec 64} (ne : StateInv.NoEmpty S) (hc : st.before = name (K.commit (rootOf (stateTrie S)) q)) :
    Broken K x S q name ∨ ((S.get K.token).code = code ∧
      Batch (tokenStore S K.token) x.transfers (tokenStore (runs K.token x.transfers S) K.token) ∧
      StateInv.NoEmpty (runs K.token x.transfers S) ∧
      st.after = name (K.commit (rootOf (stateTrie (runs K.token x.transfers S))) (q + 1#64))) := by
  obtain ⟨P, L, hrc, _, _, key, _, _, w, sat⟩ := h.provenance
  obtain ⟨f, m, n, Lg, Pb, Pa, hf, hm, hn, hlog, hb, ha, hp, hd, count, ho, closed, root, hsp, hall⟩ :=
    batch_state x.shape hrc sat
  have decoded : Spelled x w f m n Lg Pb Pa :=
    ⟨P, L, hrc, key, by rw [key]; exact sat, hf, hm, hn, hlog, hb, ha, hp, hd, count, ho, closed, root, hsp⟩
  rcases named_commit_inj (hc.symm.trans h.before) with ⟨hq, hr⟩ | c
  rotate_left
  · exact .inl ⟨w, f, m, n, Lg, Pb, Pa, decoded, .inl c⟩
  subst hq
  have ht : (Sym.pubNat x.pub 2).toAddress = K.token := by rw [h.token, toAddress_toNat]
  rw [ht] at hall
  by_cases nb : Clash (stepSeen K x S f m n Lg Pb)
  · exact .inl ⟨w, f, m, n, Lg, Pb, Pa, decoded, .inr nb⟩
  have same : xfers f m n = x.transfers := read_is_proved nb hp h.read
    (fun y hy => List.mem_append_right _ (List.mem_append_left _ hy)) (fun y hy => List.mem_append_right _ (List.mem_append_right _ hy))
    (hd.trans h.batch.symm)
  rcases hall S ne hr with c | ⟨hcode, hB, hroot⟩
  · exact absurd (c.mono fun y hy => List.mem_append_left _ hy) nb
  rw [same] at hB hroot
  exact .inr ⟨hcode, hB, noEmpty_runs _ _ S ne hcode, by rw [h.after, hroot]⟩

/-- **An account of the ledger whose state is Ethereum's.** Its key is the terms'; its commitment is of the state `S` and the count `q`; the token's
account has WETH9's bytes; and what its holders have is backed by what the ledger keeps for it. -/
structure EvmVkAccount (K : Terms) (v : VkAccount) (S : State) (q : BitVec 64) (T : Nat)
    (name : Digest → Digest := id) : Prop where
  key : v.vk = name K.vk
  opens : v.commitment = name (K.commit (rootOf (stateTrie S)) q)
  present : StateInv.NoEmpty S
  runs_weth : (S.get K.token).code = Weth9.code
  backed : Backed K.slot K.unit (tokenStore S K.token) (net v.port K.asset) T

/-- A leg keeps the account one: the state is the one after the transfers, and is backed by what the ledger keeps after. -/
theorem EvmVkAccount.after {P : Type} {name : Digest → Digest} {K : Terms} {v : VkAccount} {S : State} {q : BitVec 64} {T : Nat}
    (a : EvmVkAccount K v S q T name) {tx : Digest} {slot : Nat} {g : Leg P} {x : EvmLeg} (h : EvmShown K (v.states tx slot g) x name) :
    Broken K x S q name ∨ (Batch (tokenStore S K.token) x.transfers (tokenStore (runs K.token x.transfers S) K.token) ∧
      EvmVkAccount K (v.after g) (runs K.token x.transfers S) (q + 1#64) T name) := by
  rcases evm_leg_runs h a.present a.opens with b | ⟨_, hB, ne, hc⟩
  · exact .inl b
  obtain ⟨d, hd, hu, _⟩ := h.moved
  have hd : g.deltas = [⟨K.asset, d⟩] := hd
  obtain ⟨w, e⟩ := batch_moves hB a.backed.within K.slot
  have port : net (v.after g).port K.asset = net v.port K.asset + d.toInt := by
    simp only [VkAccount.after, SolanaSquared.net_adjust, hd, ofDeltas, List.map_cons, List.map_nil, net, ite_true, Int.add_zero]
  have kept : ∀ (ts : List Xfer) (S : State), (S.get K.token).code = Weth9.code → ((runs K.token ts S).get K.token).code = Weth9.code := by
    intro ts
    induction ts with
    | nil => intro S h; exact h
    | cons t ts ih => intro S h; exact ih _ (by unfold run1; rw [State.get_set_self]; exact h)
  refine .inr ⟨hB, a.key, hc, ne, kept _ _ a.runs_weth, w, ?_⟩
  have c := a.backed.covers
  rw [port, Int.mul_add, hu, e]
  omega

open SolanaSquared.Book (wide nar Narrow) in
/-- The step account after a batch opens to the first four words of the new commitment,
with the high eighteen bytes zero. Its backing is preserved at exactly that name. -/
theorem EvmVkAccount.after_step {P : Type} {K : Terms} {v : VkAccount} {S : State} {q : BitVec 64} {T : Nat}
    (a : EvmVkAccount K v S q T stepName) {tx : Digest} {slot : Nat} {g : Leg P} {x : EvmLeg}
    (h : EvmShown K (v.states tx slot g) x stepName) :
    Broken K x S q stepName ∨
      let S' := runs K.token x.transfers S
      Batch (tokenStore S K.token) x.transfers (tokenStore S' K.token) ∧
      EvmVkAccount K (v.after g) S' (q + 1#64) T stepName ∧
      (v.after g).vk = wide (nar K.vk) ∧ Narrow (v.after g).commitment ∧
      nar (v.after g).commitment = nar (K.commit (rootOf (stateTrie S')) (q + 1#64)) := by
  rcases a.after h with b | ⟨batch, next⟩
  · exact .inl b
  · refine .inr ⟨batch, next, next.key, ?_, ?_⟩
    · rw [next.opens]; exact (stepName_spec _).1
    · rw [next.opens]; exact (stepName_spec _).2.1

/-! ## The other two sides -/

section
open PanZk.Pool.Pool5Spend (pool5SpendCircuit pool5SpendCircuit_sat_implies_traced ValidInput5 ValidOutput5
  pool5Root pkPrf5 note5Words outputWords5 inB w4)
open PanZk.Pool.Pool5Spend.SlabAt (wordsAt)
open PanZk.Authmesh.UniformBlindVc (vcBusCommit)
open PanZk.Pool.Pool5JoinSplitAndPoi (pool5JoinSplitCircuit pool5JoinSplitCircuit_sat_implies_valid mkJoinSplitPubIo ValidPool5JoinSplit joinSplitBinding
  joinSplitRouteHash jsBindTag poiBusCommit poiBusSchemaV1 ValidJoinSplitInput JsInputAt jsIn1Base jsFlatHash jsPub jsBodyEntry)
open PanZk.Pool.PoolSpend (TraceCollision)
open PanZk.Zkvm.ShieldedPublicLiquidity (SpendPub noteAsset)
open PanZk.Zkvm.CredentialGate (Door Era Presentation DoorAct admitted_holds_credential admitted_holds_standard
  joinSplit_names_port same_nullifier_same_note real_spend_real_joinSplit nullifierCalls)

/-- What a regulated asset's pool asks of whoever takes notes out: a credential at a door, in an era of its issuers. `challenge` is what a device signs for a
transaction. `credentials` and `grants` are the trees that the era's roots are of. -/
structure Gate where
  F : Type
  pack : (Nat → Bool) → F
  packs : ∀ f g : Nat → Bool, pack f = pack g → ∀ k < 128, f k = g k
  door : Door
  era : Era
  scope : List (BitVec 64)
  challenge : Digest → Nat → UInt8
  credentials : PanZk.Pool.PoolSpend.Pool
  grants : PanZk.Pool.PoolSpend.Pool
  shallow : 2 * door.uniform.dCred < 64 ∧ 2 * door.uniform.dReg < 64
  leaves : (∀ j leaf, credentials j = some leaf → leaf.length = 4) ∧ ∀ j leaf, grants j = some leaf → leaf.length = 4
  roots : era.credRoot = pool5Root door.uniform.dCred credentials ∧ era.regRoot = pool5Root door.uniform.dReg grants

/-- The terms of the shielded account: the depth of its tree, its scope, its asset, its key, how its state is committed to, and what a spend that pays the
transaction's other accounts is bound to. -/
structure PoolTerms where
  d : Nat
  shallow : 2 * d < 64
  scope : List (BitVec 64)
  scope4 : scope.length = 4
  asset : SolanaSquared.Asset
  vk : Digest
  commit : List (List (BitVec 64)) → List (List (BitVec 64)) → List (List (BitVec 64)) → Digest
  binding : Digest → BitVec 64 → List (BitVec 64)
  bound : ∀ t out, (binding t out).length = 4
  gate : Option Gate

/-- What a leg shows a pool's gate beside its spend: a presentation, and the public words of a JoinSplit proof of the spend's nullifier: the root it is under,
its second nullifier, its two commitments, its asset, what it withdraws and its fee, its route and its two links. -/
structure GateWords where
  p : Presentation
  root : List (BitVec 64)
  nf : List (BitVec 64)
  cm₀ : List (BitVec 64)
  cm₁ : List (BitVec 64)
  asset : List (BitVec 64)
  withdraw : BitVec 64
  fee : BitVec 64
  recipient : List (BitVec 64)
  relayer : List (BitVec 64)
  chain : List (BitVec 64)
  link₀ : List (BitVec 64)
  link₁ : List (BitVec 64)

/-- The JoinSplit's binding word with the presentation's port as its memo. -/
def GateWords.binding (g : GateWords) : List (BitVec 64) := joinSplitBinding g.recipient g.relayer g.fee g.withdraw g.chain g.p.admitted.busPortCommit

/-- What a leg of the shielded account carries: the roots that notes may be spent under, the nullifiers there are and the commitments made, the spend's public
words, what it takes out of the notes, and what it shows the gate (read where the pool has one). -/
structure PoolLeg where
  anchors : List (List (BitVec 64))
  spent : List (List (BitVec 64))
  made : List (List (BitVec 64))
  spend : SpendPub
  out : BitVec 64
  shown : GateWords

def PoolTerms.words (Z : PoolTerms) (tx : Digest) (x : PoolLeg) : List (BitVec 64) :=
  x.spend.anchor ++ Z.scope ++ x.spend.nf₀ ++ x.spend.nf₁ ++ x.spend.intent ++ x.spend.keep₀ ++ x.spend.keep₁ ++ noteAsset Z.asset ++ [x.out] ++
    Z.binding tx x.out

def PoolLeg.made' (x : PoolLeg) : List (List (BitVec 64)) := x.made ++ [x.spend.intent, x.spend.keep₀, x.spend.keep₁]

/-- The public capability holder committed in the port. A venue can share this
capability among all presenters. Each spend key stays private to the JoinSplit. -/
def portHolder : Presentation → List (BitVec 64)
  | .uniformBlind s => s.leafHolder
  | .standardSdJwt s => s.leafHolder
  | .standardMdl s => s.leafHolder

/-- The ownership proof checked by the venue uses both spend nullifiers
and the spend's anchor. Its memo binds the approved presentation. -/
def GateTrace (Z : PoolTerms) (x : PoolLeg) (w : Nat → BitVec 64) : Prop :=
  (pool5JoinSplitCircuit Z.d).Sat (mkJoinSplitPubIo x.spend.anchor Z.scope x.spend.nf₀ x.spend.nf₁
    x.shown.cm₀ x.shown.cm₁ x.shown.asset x.shown.withdraw x.shown.fee x.shown.binding x.shown.link₀ x.shown.link₁) w

/-- The public comparisons performed before opening the JoinSplit. -/
def checksOwnership (Z : PoolTerms) (x : PoolLeg) : Bool :=
  decide (x.shown.root = x.spend.anchor ∧ x.shown.nf = x.spend.nf₁ ∧
    x.shown.p.admitted.busPortCommit ≠ List.replicate 4 0#64 ∧
    x.shown.recipient = List.replicate 4 0#64 ∧ x.shown.relayer = List.replicate 4 0#64 ∧
    x.shown.chain = Z.scope ∧ x.shown.withdraw = 0#64 ∧ x.shown.fee = 0#64)

theorem gateTrace_of_checks {Z : PoolTerms} {x : PoolLeg} {w : Nat → BitVec 64}
    (checked : checksOwnership Z x = true)
    (sat : (pool5JoinSplitCircuit Z.d).Sat (mkJoinSplitPubIo x.shown.root Z.scope x.spend.nf₀ x.shown.nf
    x.shown.cm₀ x.shown.cm₁ x.shown.asset x.shown.withdraw x.shown.fee x.shown.binding x.shown.link₀ x.shown.link₁) w) : GateTrace Z x w := by
  unfold checksOwnership at checked
  obtain ⟨anchor, second, _⟩ := of_decide_eq_true checked
  rw [anchor, second] at sat
  exact sat

#tooth wrong_ownership_nullifier_refused :
    ∀ (Z : PoolTerms) (x : PoolLeg), x.shown.nf ≠ x.spend.nf₁ → checksOwnership Z x = false := by
  intro Z x wrong
  simp [checksOwnership, wrong]

#assert_std_axioms gateTrace_of_checks wrong_ownership_nullifier_refused

/-- What the gate checks beside the spend: a JoinSplit proof of the spend's nullifier whose memo is the `DRGLINK/BUS/v1` port of a presentation that the door
lets in, with its proofs. No public word of these says who the holder is. -/
structure GateShown (Z : PoolTerms) (G : Gate) (st : LegStatement) (x : PoolLeg) : Prop where
  admits : G.door.Admits G.era G.scope (BitVec.ofNat 64 st.slot) (G.challenge st.tx) x.shown.p
  ownership : checksOwnership Z x = true
  proved : G.door.Proved G.pack x.shown.p
  uniform : ∀ s, x.shown.p = .uniformBlind s → G.door.uniform.port = true
  port : x.shown.p.admitted.busPortCommit.length = 4
  shaped : x.shown.root.length = 4 ∧ x.shown.cm₀.length = 4 ∧ x.shown.cm₁.length = 4 ∧ x.shown.asset.length = 4 ∧
    x.shown.link₀.length = 4 ∧ x.shown.link₁.length = 4
  sat : ∃ w, (pool5JoinSplitCircuit Z.d).Sat (mkJoinSplitPubIo x.shown.root Z.scope x.spend.nf₀ x.shown.nf
    x.shown.cm₀ x.shown.cm₁ x.shown.asset x.shown.withdraw x.shown.fee x.shown.binding x.shown.link₀ x.shown.link₁) w

/-- **What the shielded account's verifier checks**: the state before and after, a kept root, new nullifiers, the spend's proof, bound to the transaction, and
that the account pays what the spend takes out. With a gate, what `GateShown` says too. -/
structure PoolShown (Z : PoolTerms) (st : LegStatement) (x : PoolLeg) : Prop where
  shaped : x.spend.Shaped
  small : 0 < x.out.toNat ∧ x.out.toNat < 2 ^ 63
  deltas : st.deltas = [⟨Z.asset, -x.out⟩]
  before : st.before = Z.commit x.anchors x.spent x.made
  after : st.after = Z.commit (pool5Root Z.d (fun i => x.made'[i]?) :: x.anchors) (x.spend.nf₁ :: x.spend.nf₀ :: x.spent) x.made'
  known : x.spend.anchor ∈ x.anchors
  fresh : x.spend.nf₀ ∉ x.spent ∧ x.spend.nf₁ ∉ x.spent
  sat : ∃ w, (pool5SpendCircuit Z.d).Sat (Z.words st.tx x) w
  gated : ∀ G, Z.gate = some G → GateShown Z G st x

/-- **What the pool pays comes out of notes**: two inputs of the asset, opened with their keys, are worth what leaves and what three new notes take. -/
theorem pool_leg_pays {Z : PoolTerms} {st : LegStatement} {x : PoolLeg} (h : PoolShown Z st x) :
    ∃ (w : Nat → BitVec 64) (e₀ e₁ o₀ o₁ o₂ : BitVec 64)
      (v₀ : ValidInput5 Z.d x.spend.anchor Z.scope x.spend.nf₀ (noteAsset Z.asset) e₀)
      (v₁ : ValidInput5 Z.d x.spend.anchor Z.scope x.spend.nf₁ (noteAsset Z.asset) e₁)
      (a : ValidOutput5 (noteAsset Z.asset) x.spend.intent o₀)
      (b : ValidOutput5 (noteAsset Z.asset) x.spend.keep₀ o₁)
      (c : ValidOutput5 (noteAsset Z.asset) x.spend.keep₁ o₂),
      (pool5SpendCircuit Z.d).Sat (Z.words st.tx x) w ∧
      (v₀.cm = w4 w (inB Z.d 0 + 972) ∧ v₀.leafIdx = w (inB Z.d 0 + 21) ∧ v₀.AtWords w 0) ∧
      (v₁.cm = w4 w (inB Z.d 1 + 972) ∧ v₁.leafIdx = w (inB Z.d 1 + 21) ∧ v₁.AtWords w 1) ∧
      note5Words (noteAsset Z.asset) o₀ a.owner a.appTag a.salt = outputWords5 w Z.d 0 ∧
      note5Words (noteAsset Z.asset) o₁ b.owner b.appTag b.salt = outputWords5 w Z.d 1 ∧
      note5Words (noteAsset Z.asset) o₂ c.owner c.appTag c.salt = outputWords5 w Z.d 2 ∧
      e₀.toNat + e₁.toNat = o₀.toNat + o₁.toNat + o₂.toNat + x.out.toNat ∧ x.spend.nf₀ ≠ x.spend.nf₁ := by
  obtain ⟨w, sat⟩ := h.sat
  have s := h.shaped
  obtain ⟨as, e₀, e₁, o₀, o₁, o₂, _, ⟨v₀, h₀⟩, ⟨v₁, h₁⟩, ⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩, bal, pub, ne, _⟩ :=
    pool5SpendCircuit_sat_implies_traced Z.d Z.shallow x.spend.anchor Z.scope x.spend.nf₀ x.spend.nf₁ x.spend.intent x.spend.keep₀ x.spend.keep₁
      (noteAsset Z.asset) (Z.binding st.tx x.out) x.out s.anchor Z.scope4 s.nf₀ s.nf₁ s.intent s.keep₀ s.keep₁ rfl (Z.bound _ _) w sat
  obtain rfl := pub (fun e => by have := h.small.1; rw [e] at this; exact absurd this (by decide))
  exact ⟨w, e₀, e₁, o₀, o₁, o₂, v₀, v₁, a, b, c, sat, h₀, h₁, ha, hb, hc, bal, ne⟩

/-- Keep the port's actual holder alongside the admitted credential, for each door format. -/
theorem gate_port (hG : Dsig.Curves.P256.GroupLaw) {G : Gate} {st : LegStatement} {p : Presentation}
    (adm : G.door.Admits G.era G.scope (BitVec.ofNat 64 st.slot) (G.challenge st.tx) p)
    (proved : G.door.Proved G.pack p) (uniform : ∀ s, p = .uniformBlind s → G.door.uniform.port = true) :
    ∃ a : DoorAct G.door G.credentials G.scope, G.door.takes a.kind = true ∧ a.tag = p.admitted.scopeTag ∧ a.tag ∉ G.era.revoked ∧
      ∃ (schema budget ops : BitVec 64) (salt : List (BitVec 64)), salt.length = 4 ∧
        p.admitted.busPortCommit = vcBusCommit schema a.leaf (portHolder p) budget ops salt := by
  cases p with
  | uniformBlind s =>
    obtain ⟨ht, hadm⟩ := adm
    obtain ⟨w, sat⟩ := proved
    obtain ⟨a, _, port, _⟩ := admitted_holds_credential G.door.uniform G.shallow.1 G.shallow.2
      G.credentials G.grants G.leaves.1 G.leaves.2 G.era G.roots.1 G.roots.2 G.scope _ s hadm w sat
    obtain ⟨schema, salt, len, pin⟩ := port (uniform s rfl)
    exact ⟨.uniformBlind ⟨G.era.issuerEpoch, s.scopeTag, G.credentials, fun _ _ h => h, a⟩, ht,
      rfl, hadm.hunrevoked, schema, s.effBudget, s.effOps, salt, len, pin⟩
  | standardSdJwt s =>
    obtain ⟨ht, hadm⟩ := adm
    obtain ⟨proofs⟩ := proved
    obtain ⟨a⟩ := admitted_holds_standard hG G.pack G.packs G.door.sdJwt G.era G.scope _ _ s hadm proofs
    obtain ⟨salt, len, pin⟩ := a.outputs.2
    exact ⟨.standardSdJwt ⟨_, _, s, hadm.hrequest, hadm.hok, hadm.hreadable, a⟩, ht, rfl, hadm.hunrevoked,
      s.busSchema, s.effBudget, s.effOps, salt, len, pin⟩
  | standardMdl s =>
    obtain ⟨ht, hadm⟩ := adm
    obtain ⟨proofs⟩ := proved
    obtain ⟨a⟩ := admitted_holds_standard hG G.pack G.packs G.door.mdl G.era G.scope _ _ s hadm proofs
    obtain ⟨salt, len, pin⟩ := a.outputs.2
    exact ⟨.standardMdl ⟨_, _, s, hadm.hrequest, hadm.hok, hadm.hreadable, a⟩, ht, rfl, hadm.hunrevoked,
      s.busSchema, s.effBudget, s.effOps, salt, len, pin⟩

/-- The same private key opens both nullifiers at the same index.
For a real spend the checked JoinSplit contains that key in its real slot
and its association link commits to the very note the spend consumed. -/
theorem gate_owner {d : Nat} {rootS rootJ scope nf txS txJ link : List (BitVec 64)}
    {eff val : BitVec 64} {w : Nat → BitVec 64} {b : Nat}
    (hd : 2 * d < 64) (hs : scope.length = 4)
    (v : ValidInput5 d rootS scope nf txS eff) {j : ValidJoinSplitInput d rootJ scope txJ nf link val}
    (atSlot : JsInputAt w b j) :
    (v.skSpend = j.skSpend ∧ v.leafIdx = j.leafIdx ∧
      (v.isDummy = false → j.isDummy = false ∧ w b = 0#64 ∧
        v.skSpend = wordsAt w (b + 3) 4 ∧
        link = poiBusCommit poiBusSchemaV1 v.cm v.leafIdx scope 0#64 j.busSalt)) ∨
      TraceCollision (nullifierCalls v j) := by
  rcases same_nullifier_same_note hs v j with ⟨sk, cm, idx⟩ | c
  · refine .inl ⟨sk, idx, fun real => ?_⟩
    have hj := real_spend_real_joinSplit hd v j real idx
    refine ⟨hj, atSlot.1 hj, sk.trans atSlot.2.2.1, ?_⟩
    rw [cm, idx]
    simpa [hj] using j.hpoiLink
  · exact .inr c

abbrev GateOpening (Z : PoolTerms) (x : PoolLeg) :=
  ValidPool5JoinSplit Z.d x.spend.anchor Z.scope x.spend.nf₀ x.spend.nf₁ x.shown.cm₀ x.shown.cm₁
    x.shown.asset x.shown.withdraw x.shown.fee x.shown.binding x.shown.link₀ x.shown.link₁

/-- **Each real spend opens in the JoinSplit naming the admitted credential.**
The capability is the venue's. The private spend keys and note commitments
occur in the matching slots of the proof bound to the credential port.
Whoever made the presentation the leg shows holds a credential that the door
takes, with a tag that is not revoked. The spend has an opening of the note it takes and the JoinSplit has an opening; every opening of the JoinSplit
has the presentation's port as its own memo, and the key and place of every opening of the spend's note are its input's: so the note's owner named
that credential. Each exception is a pair of calls of a hash that collide, at those openings and the words the leg shows. -/
theorem gated_note_is_a_credential_holders (hG : Dsig.Curves.P256.GroupLaw) {Z : PoolTerms} {st : LegStatement} {x : PoolLeg} (h : PoolShown Z st x)
    {G : Gate} (gate : Z.gate = some G) :
    ∃ a : DoorAct G.door G.credentials G.scope, G.door.takes a.kind = true ∧ a.tag = x.shown.p.admitted.scopeTag ∧ a.tag ∉ G.era.revoked ∧
      (∃ (schema budget ops : BitVec 64) (salt : List (BitVec 64)), salt.length = 4 ∧ x.shown.p.admitted.busPortCommit =
        vcBusCommit schema a.leaf (portHolder x.shown.p) budget ops salt) ∧
      x.shown.nf = x.spend.nf₁ ∧
      (∃ (e₀ e₁ : BitVec 64)
          (v₀ : ValidInput5 Z.d x.spend.anchor Z.scope x.spend.nf₀ (noteAsset Z.asset) e₀)
          (v₁ : ValidInput5 Z.d x.spend.anchor Z.scope x.spend.nf₁ (noteAsset Z.asset) e₁),
        (0 < e₀.toNat ∧ v₀.isDummy = false) ∨ (0 < e₁.toNat ∧ v₁.isDummy = false)) ∧
      (∀ V : GateOpening Z x, (V.memoHash = x.shown.p.admitted.busPortCommit ∨ TraceCollision
        [(jsBindTag, joinSplitRouteHash V.recipient V.relayer V.targetChainScope ++ [x.shown.fee, x.shown.withdraw] ++ V.memoHash),
         (jsBindTag, joinSplitRouteHash x.shown.recipient x.shown.relayer x.shown.chain ++ [x.shown.fee, x.shown.withdraw] ++
           x.shown.p.admitted.busPortCommit)]) ∧
        (∀ e (v : ValidInput5 Z.d x.spend.anchor Z.scope x.spend.nf₀ (noteAsset Z.asset) e),
          v.skSpend = V.in0.skSpend ∧ v.leafIdx = V.in0.leafIdx ∨ TraceCollision (nullifierCalls v V.in0)) ∧
        ∀ e (v : ValidInput5 Z.d x.spend.anchor Z.scope x.spend.nf₁ (noteAsset Z.asset) e),
          v.skSpend = V.in1.skSpend ∧ v.leafIdx = V.in1.leafIdx ∨ TraceCollision (nullifierCalls v V.in1)) ∧
      (∃ (w : Nat → BitVec 64) (V : GateOpening Z x), GateTrace Z x w ∧ JsInputAt w 47 V.in0 ∧
        JsInputAt w (jsIn1Base jsFlatHash Z.d jsPub jsBodyEntry) V.in1) ∧
      ∀ (w : Nat → BitVec 64) (V : GateOpening Z x), JsInputAt w 47 V.in0 →
        JsInputAt w (jsIn1Base jsFlatHash Z.d jsPub jsBodyEntry) V.in1 →
        (∀ e (v : ValidInput5 Z.d x.spend.anchor Z.scope x.spend.nf₀ (noteAsset Z.asset) e),
          (v.skSpend = V.in0.skSpend ∧ v.leafIdx = V.in0.leafIdx ∧
            (v.isDummy = false → V.in0.isDummy = false ∧ w 47 = 0#64 ∧
              v.skSpend = wordsAt w (47 + 3) 4 ∧
              x.shown.link₀ = poiBusCommit poiBusSchemaV1 v.cm v.leafIdx Z.scope 0#64 V.in0.busSalt)) ∨
          TraceCollision (nullifierCalls v V.in0)) ∧
        ∀ e (v : ValidInput5 Z.d x.spend.anchor Z.scope x.spend.nf₁ (noteAsset Z.asset) e),
          (v.skSpend = V.in1.skSpend ∧ v.leafIdx = V.in1.leafIdx ∧
            (v.isDummy = false → V.in1.isDummy = false ∧ w (jsIn1Base jsFlatHash Z.d jsPub jsBodyEntry) = 0#64 ∧
              v.skSpend = wordsAt w ((jsIn1Base jsFlatHash Z.d jsPub jsBodyEntry) + 3) 4 ∧
              x.shown.link₁ = poiBusCommit poiBusSchemaV1 v.cm v.leafIdx Z.scope 0#64 V.in1.busSalt)) ∨
          TraceCollision (nullifierCalls v V.in1) := by
  have g := h.gated G gate
  obtain ⟨a, takes, tag, live, port⟩ := gate_port hG (G := G) (st := st) g.admits g.proved g.uniform
  obtain ⟨_, e₀, e₁, _, _, _, v₀, v₁, _, _, _, _, _, _, _, _, _, bal, _⟩ := pool_leg_pays h
  obtain ⟨w, sat⟩ := g.sat
  have hw := gateTrace_of_checks g.ownership sat
  have checked := g.ownership
  unfold checksOwnership at checked
  obtain ⟨anchor, second, _⟩ := of_decide_eq_true checked
  obtain ⟨s1, s2, s3, s4, s5, s6⟩ := g.shaped
  obtain ⟨V, at₀, at₁⟩ := pool5JoinSplitCircuit_sat_implies_valid Z.d Z.shallow x.spend.anchor Z.scope x.spend.nf₀ x.spend.nf₁ x.shown.cm₀ x.shown.cm₁
    x.shown.asset x.shown.withdraw x.shown.fee _ x.shown.link₀ x.shown.link₁ (anchor ▸ s1) Z.scope4 h.shaped.nf₀ h.shaped.nf₁ s2 s3 s4 rfl s5 s6 w hw
  have contributes : (0 < e₀.toNat ∧ v₀.isDummy = false) ∨ (0 < e₁.toNat ∧ v₁.isDummy = false) := by
    have := h.small.1
    by_cases pos : 0 < e₀.toNat
    · refine .inl ⟨pos, ?_⟩
      cases r : v₀.isDummy with
      | false => rfl
      | true => simp [v₀.heff, r] at pos
    · have pos' : 0 < e₁.toNat := by omega
      refine .inr ⟨pos', ?_⟩
      cases r : v₁.isDummy with
      | false => rfl
      | true => simp [v₁.heff, r] at pos'
  exact ⟨a, takes, tag, live, port, second, ⟨e₀, e₁, v₀, v₁, contributes⟩,
    fun U => ⟨joinSplit_names_port U x.shown.recipient x.shown.relayer x.shown.chain _ g.port rfl,
      fun _ v => (same_nullifier_same_note Z.scope4 v U.in0).imp_left fun eq => ⟨eq.1, eq.2.2⟩,
      fun _ v => (same_nullifier_same_note Z.scope4 v U.in1).imp_left fun eq => ⟨eq.1, eq.2.2⟩⟩,
    ⟨w, V, hw, at₀, at₁⟩, fun _ _ left right =>
    ⟨fun _ v => gate_owner Z.shallow Z.scope4 v left,
      fun _ v => gate_owner Z.shallow Z.scope4 v right⟩⟩

end

open Trjitt.Compile.Weth (wethBytes credited u256At)

/-- **What the evidence of the Solana side says**: a run of trjitt's transfer program (`Weth9Solana.transfer_refines` is its refinement of the token's
code) on the runtime's input `d`. The transaction writes the payer's account, whose tokens are the input's balance before and after, and the program
credits the key of the account at `door`, which is not Solana's: what it is credited is for the ledger's legs. -/
structure SvmRan (K : Terms) (door : Digest) (st : SvmStatement) (d : ByteArray) : Prop where
  size : 31216 ≤ d.size
  ran : wethBytes d = .ok (credited d)
  to : u256At d 20832 = door.toNat % 2 ^ 256
  accounts : ∃ k l l' b b' y y', st.before = [(k, some (.svm l (some (K.asset, b)) y))] ∧ st.after = [(k, .svm l' (some (K.asset, b')) y')] ∧
    u256At d 10464 = K.unit * b ∧ u256At (credited d) 10464 = K.unit * b'

/-- The program takes from the payer what the instruction says, and the payer had it. -/
theorem svm_pays {K : Terms} {door : Digest} {st : SvmStatement} {d : ByteArray} (h : SvmRan K door st d) {b b' : Nat}
    (e : u256At d 10464 = K.unit * b) (e' : u256At (credited d) 10464 = K.unit * b') : b' ≤ b ∧ K.unit * (b - b') = u256At d 31152 := by
  have acc := ((Trjitt.Compile.Weth.wethBytes_ok_iff d _).1 h.ran).1
  have f := acc.funds
  have s := Trjitt.Compile.Weth.credited_src d h.size f
  rw [e, e'] at s
  rw [e] at f
  have le : b' ≤ b := Nat.le_of_mul_le_mul_left (by omega) K.unit_pos
  refine ⟨le, ?_⟩
  rw [Nat.mul_sub]; omega

/-! ## One transaction -/

variable {P : Type}

/-- For a WETH9 proof `batch` resolves its registration and reads the public data. It returns
`none` on direct MPT evidence. Only the circuit branch needs a satisfying assignment. -/
structure Checks (be : Backend P) (K : Terms) (Z : PoolTerms) (batch : P → Option EvmLeg)
    (name : Digest → Digest := id) : Prop where
  evm : ∀ st p x, batch p = some x → be.leg (name K.vk) st p = true → EvmShown K st x name
  pool : ∀ st p, be.leg Z.vk st p = true → ∃ x, PoolShown Z st x

/-- The same of the evidence for Solana's side of the transaction `e`, whose message calls the transfer program: where it is accepted, the program ran. -/
def ChecksRun (be : Backend P) (s : L2State) (e : Exec P) (K : Terms) (door : Digest) : Prop :=
  ∀ p, be.bytecode (SolanaSquared.statementOf s e) p = true → ∃ d, SvmRan K door (SolanaSquared.statementOf s e) d

/-- Each leg of an accepted list whose accounts are distinct was proved from the account as it was before the list, and leaves it as the leg says. -/
theorem legs_at {cfg : Config} {be : Backend P} {tx : Digest} {slot : Nat} : ∀ (gs : List (Leg P)) {l l' : SolanaSquared.Ledger},
    SolanaSquared.legAllCfg cfg be tx slot l gs = some l' → (gs.map (·.key)).Nodup → ∀ g ∈ gs, ∀ v, SolanaSquared.get g.key l = some (.vk v) →
      be.leg v.vk (v.states tx slot g) g.proof = true ∧ SolanaSquared.get g.key l' = some (.vk (v.after g))
  | [], _, _, _, _, _, m, _, _ => absurd m List.not_mem_nil
  | y :: gs, l, l', h, nd, g, m, v, at_ => by
    simp only [List.map_cons, List.nodup_cons] at nd
    simp only [SolanaSquared.legAllCfg] at h
    split at h
    · cases h
    rename_i l₁ e
    obtain ⟨u, gu, ok, _, rfl⟩ := SolanaSquared.legCfg_some e
    rcases List.mem_cons.1 m with rfl | m
    · obtain rfl := SolanaSquared.Account.vk.inj (Option.some.inj (gu.symm.trans at_))
      exact ⟨ok, by rw [SolanaSquared.legAllCfg_other gs h nd.1, SolanaSquared.get_put, ite_eq_left rfl]⟩
    · refine legs_at gs h nd.2 g m v ?_
      rw [SolanaSquared.get_put, ite_eq_right fun q : y.key = g.key => nd.1 (q ▸ List.mem_map_of_mem (f := (·.key)) m)]
      exact at_

/-- And each leaves its account solvent. -/
theorem legs_solvent {P : Type} {cfg : Config} {be : Backend P} {tx : Digest} {slot : Nat} : ∀ (gs : List (Leg P)) {l l' : SolanaSquared.Ledger},
    SolanaSquared.legAllCfg cfg be tx slot l gs = some l' → (gs.map (·.key)).Nodup → ∀ g ∈ gs, ∀ v, SolanaSquared.get g.key l = some (.vk v) →
      SolanaSquared.portSolvent cfg g.key (v.after g).port = true
  | [], _, _, _, _, _, m, _, _ => absurd m List.not_mem_nil
  | y :: gs, l, l', h, nd, g, m, v, at_ => by
    simp only [List.map_cons, List.nodup_cons] at nd
    simp only [SolanaSquared.legAllCfg] at h
    split at h
    · cases h
    rename_i l₁ e
    obtain ⟨u, gu, _, ok, rfl⟩ := SolanaSquared.legCfg_some e
    rcases List.mem_cons.1 m with rfl | m
    · obtain rfl := SolanaSquared.Account.vk.inj (Option.some.inj (gu.symm.trans at_))
      exact ok
    · refine legs_solvent gs h nd.2 g m v ?_
      rw [SolanaSquared.get_put, ite_eq_right fun q : y.key = g.key => nd.1 (q ▸ List.mem_map_of_mem (f := (·.key)) m)]
      exact at_

/-- The single payer written by the program, read back from both ledgers. -/
def SvmDebit (K : Terms) (s s' : L2State) (e : Exec P) (d : ByteArray) (b b' : Nat) : Prop :=
  ∃ k n n' z z', SolanaSquared.get k s.accounts = some (.svm n (some (K.asset, b)) z) ∧
    e.writes = [(k, .svm n' (some (K.asset, b')) z')] ∧
    SolanaSquared.get k s'.accounts = some (.svm n' (some (K.asset, b')) z') ∧
    u256At d 10464 = K.unit * b ∧ u256At (credited d) 10464 = K.unit * b' ∧
    b' ≤ b ∧ K.unit * (b - b') = u256At d 31152

/-- The legs operate on verifier accounts, so none can overwrite the payer. -/
theorem svm_debit {cfg : Config} {be : Backend P} {s s' : L2State} {e : Exec P}
    {l : SolanaSquared.Ledger} {written : SolanaSquared.Balances}
    (ew : SolanaSquared.writeAll cfg s.accounts e.writes = some (l, written))
    (el : SolanaSquared.legAllCfg cfg be e.tx s.slot l e.legs = some s'.accounts)
    {K : Terms} {door : Digest} {d : ByteArray} (hd : SvmRan K door (SolanaSquared.statementOf s e) d)
    {k n n' b b' z z'}
    (hb : (SolanaSquared.statementOf s e).before = [(k, some (.svm n (some (K.asset, b)) z))])
    (ha : (SolanaSquared.statementOf s e).after = [(k, .svm n' (some (K.asset, b')) z')])
    (e1 : u256At d 10464 = K.unit * b) (e2 : u256At (credited d) 10464 = K.unit * b') :
    SvmDebit K s s' e d b b' := by
  change e.writes = _ at ha
  change e.writes.map (fun w => (w.1, SolanaSquared.get w.1 s.accounts)) = _ at hb
  rw [ha] at hb ew
  simp only [List.map_cons, List.map_nil, List.cons.injEq, Prod.mk.injEq, true_and, and_true] at hb
  refine ⟨k, n, n', z, z', hb, ha, ?_, e1, e2, svm_pays hd e1 e2⟩
  have at_payer : SolanaSquared.get k l = some (.svm n' (some (K.asset, b')) z') := by
    simp only [SolanaSquared.writeAll, SolanaSquared.write] at ew
    split at ew
    · cases ew
    rename_i l₁ w e₁
    simp only [Option.some.injEq, Prod.mk.injEq] at ew
    obtain ⟨rfl, _⟩ := ew
    split at e₁
    · simp only [Option.some.injEq, Prod.mk.injEq] at e₁
      rw [← e₁.1, SolanaSquared.get_put, ite_eq_left rfl]
    · cases e₁
  have away : k ∉ e.legs.map (·.key) := by
    intro m
    obtain ⟨g, mg, rfl⟩ := List.mem_map.mp m
    obtain ⟨v, _, at_leg, _⟩ := SolanaSquared.legAllCfg_each _ el g mg
    rw [at_leg] at at_payer
    cases at_payer
  exact (SolanaSquared.legAllCfg_other _ el away).trans at_payer

/-- What one accepted transaction did on each side. -/
structure Done (cfg : Config) (be : Backend P) (s s' : L2State) (e : Exec P) (K : Terms) (Z : PoolTerms) (door : Digest) (gE gP : Leg P)
    (vE vP : VkAccount) (S : State) (q : BitVec 64) (T : Nat) (batch : P → Option EvmLeg)
    (name : Digest → Digest := id) : Prop where
  /-- Of Solana's accounts nothing is written, or its evidence was accepted; and evidence of a run is a run of the program. -/
  svm : ∃ l written, SolanaSquared.writeAll cfg s.accounts e.writes = some (l, written) ∧
    SolanaSquared.legAllCfg cfg be e.tx s.slot l e.legs = some s'.accounts ∧
    SolanaSquared.balanced (SolanaSquared.flow e written) = true ∧
    (e.writes = [] ∨ e.writes ≠ [] ∧ (
      (∃ p, e.evidence = .bytecode p ∧ be.bytecode (SolanaSquared.statementOf s e) p = true ∧
        ∃ d b b', SvmRan K door (SolanaSquared.statementOf s e) d ∧ SvmDebit K s s' e d b b') ∨
      (∃ p, e.evidence = .builtin p ∧ be.builtin (SolanaSquared.statementOf s e) p = true) ∨
      ∃ p, e.evidence = .ordered p ∧ be.ordered (SolanaSquared.statementOf s e) p = true ∧
        ∃ dep msg, 0 < s.inbox ∧ cfg.deposits[s.inbox - 1]? = some dep ∧ dep.call = some msg ∧ cfg.salt e.tx = some msg))
  /-- The shielded account's leg is what its verifier checks, and the ledger has the account after it. -/
  pool : (∃ x, PoolShown Z (vP.states e.tx s.slot gP) x) ∧ SolanaSquared.get gP.key s'.accounts = some (.vk (vP.after gP))
  /-- The transfers ran the token's code on the state that the account's commitment was of, and it is of the state they left now; or a hash is broken. -/
  evm : ∃ x, batch gE.proof = some x ∧ EvmShown K (vE.states e.tx s.slot gE) x name ∧
    SolanaSquared.get gE.key s'.accounts = some (.vk (vE.after gE)) ∧
    (Broken K x S q name ∨ (Batch (tokenStore S K.token) x.transfers (tokenStore (runs K.token x.transfers S) K.token) ∧
      EvmVkAccount K (vE.after gE) (runs K.token x.transfers S) (q + 1#64) T name))
  /-- Of every asset: what the ledger holds, with its fees, changed by what left to L1 and by nothing else. -/
  conserved : ∀ a, supply s' a = supply s a - net (amounts e.exits) a
  /-- And no part of the transaction was done before. -/
  once : e.tx ∉ s.done ∧ e.tx ∈ s'.done

/-- **One transaction over Solana's accounts, an account with Ethereum's state and shielded notes.** Whenever the kernel accepts an execution with a leg of
each account: the evidence for Solana's side is of a run of the transfer program (or of conservation steps); the shielded side is a spend of notes;
the transfers of Ethereum's side ran WETH9's deployed bytes in Jaune, from the state its commitment was of to the one it is of now, whose holders are
again backed by what the ledger keeps for them, or a hash is broken at named inputs; and of no asset is there a unit more or less than what
went to L1. -/
theorem atomic_exec_sound {cfg : Config} {be : Backend P} {s s' : L2State} {e : Exec P} (h : SolanaSquared.apply cfg be s (.exec e) = some s')
    {K : Terms} {Z : PoolTerms} {door : Digest} {batch : P → Option EvmLeg} {name : Digest → Digest}
    (checks : Checks be K Z batch name) (program : ChecksRun be s e K door) (apart : (e.legs.map (·.key)).Nodup)
    {gE gP : Leg P} {x : EvmLeg} (zk : batch gE.proof = some x) (mE : gE ∈ e.legs)
    (mP : gP ∈ e.legs) {vE vP : VkAccount} (aE : SolanaSquared.get gE.key s.accounts = some (.vk vE))
    (aP : SolanaSquared.get gP.key s.accounts = some (.vk vP)) (kP : vP.vk = Z.vk) {S : State} {q : BitVec 64} {T : Nat}
    (evm : EvmVkAccount K vE S q T name) :
    Done cfg be s s' e K Z door gE gP vE vP S q T batch name := by
  obtain ⟨fresh, ev, l, written, l', ew, el, bal, _, hs⟩ := SolanaSquared.clear_some (SolanaSquared.exec_clears h).2
  obtain ⟨okE, nowE⟩ := legs_at _ el apart gE mE vE (SolanaSquared.writeAll_vk _ ew aE)
  obtain ⟨okP, nowP⟩ := legs_at _ el apart gP mP vP (SolanaSquared.writeAll_vk _ ew aP)
  have acc : s'.accounts = l' := by rw [hs]
  rw [evm.key] at okE
  rw [kP] at okP
  have hx := checks.evm _ _ _ zk okE
  refine ⟨?_, ⟨checks.pool _ _ okP, acc ▸ nowP⟩, ⟨x, zk, hx, acc ▸ nowE, evm.after hx⟩, fun a => ?_, ?_⟩
  · rw [← acc] at el
    refine ⟨l, written, ew, el, bal, ?_⟩
    by_cases empty : e.writes = []
    · exact .inl empty
    have ok := ev.resolve_left empty
    refine .inr ⟨empty, ?_⟩
    cases he : e.evidence with
    | bytecode p =>
      rw [he] at ok
      obtain ⟨d, hd⟩ := program _ ok
      obtain ⟨k, n, n', b, b', z, z', hb, ha, e1, e2⟩ := hd.accounts
      exact .inl ⟨p, rfl, ok, d, b, b', hd, svm_debit ew el hd hb ha e1 e2⟩
    | builtin p => rw [he] at ok; exact .inr (.inl ⟨p, rfl, ok⟩)
    | ordered p =>
      rw [he] at ok
      exact .inr (.inr ⟨p, rfl, ok, SolanaSquared.ordered_in_turn (SolanaSquared.exec_clears h).2 empty he⟩)
  · have c := SolanaSquared.apply_conserves h a
    have v : net s'.vault a = net s.vault a - net (amounts e.exits) a := by
      rw [hs]; simp only [SolanaSquared.net_adjust, SolanaSquared.net_neg]; omega
    omega
  · rw [hs]
    exact ⟨by simpa using fresh, List.mem_cons_self ..⟩

/-- With bytecode evidence and nonempty writes, the kernel checked and applied
a transfer of the payer's balance on top of the two account proofs. -/
theorem atomic_svm_evm_pool5_exec_sound {cfg : Config} {be : Backend P} {s s' : L2State} {e : Exec P} (h : SolanaSquared.apply cfg be s (.exec e) = some s')
    {K : Terms} {Z : PoolTerms} {door : Digest} {batch : P → Option EvmLeg} {name : Digest → Digest}
    (checks : Checks be K Z batch name) (program : ChecksRun be s e K door) (apart : (e.legs.map (·.key)).Nodup)
    {gE gP : Leg P} {x : EvmLeg} (zk : batch gE.proof = some x) (mE : gE ∈ e.legs)
    (mP : gP ∈ e.legs) {vE vP : VkAccount} (aE : SolanaSquared.get gE.key s.accounts = some (.vk vE))
    (aP : SolanaSquared.get gP.key s.accounts = some (.vk vP)) (kP : vP.vk = Z.vk) {S : State} {q : BitVec 64} {T : Nat}
    (evm : EvmVkAccount K vE S q T name) {p : P} (ran : e.evidence = .bytecode p)
    (writes : e.writes ≠ []) :
    Done cfg be s s' e K Z door gE gP vE vP S q T batch name ∧
      be.bytecode (SolanaSquared.statementOf s e) p = true ∧
      ∃ d b b', SvmRan K door (SolanaSquared.statementOf s e) d ∧ SvmDebit K s s' e d b b' := by
  have result := atomic_exec_sound h checks program apart zk mE mP aE aP kP evm
  obtain ⟨_, _, _, _, _, branches⟩ := result.svm
  obtain ⟨_, alternatives⟩ := branches.resolve_left writes
  refine ⟨result, ?_⟩
  rcases alternatives with ⟨p', hp, ok, run⟩ | ⟨p', hp, _⟩ | ⟨p', hp, _⟩
  · obtain rfl := SolanaSquared.Evidence.bytecode.inj (ran.symm.trans hp)
    exact ⟨ok, run⟩
  · cases ran.symm.trans hp
  · cases ran.symm.trans hp

theorem out_toInt {x : BitVec 64} (h : 0 < x.toNat) (h' : x.toNat < 2 ^ 63) : (-x).toInt = -(x.toNat : Int) := by
  rw [BitVec.toInt_eq_toNat_cond, BitVec.toNat_neg, Nat.mod_eq_of_lt (by omega)]
  split <;> omega

/-- **To the unit.** A payer's tokens on Solana and notes of the pool, both of one asset, go to the account with Ethereum's state in one transaction. What
the payer's account lost with what the notes paid is what the ledger keeps more for that account with what went to L1; and that is what the reserve gave its
holders in the token's storage, by the terms' unit. -/
theorem atomic_to_the_unit {cfg : Config} {be : Backend P} {s s' : L2State} {e : Exec P} (h : SolanaSquared.apply cfg be s (.exec e) = some s')
    {K : Terms} {Z : PoolTerms} {door : Digest} {batch : P → Option EvmLeg} {name : Digest → Digest}
    (checks : Checks be K Z batch name) (program : ChecksRun be s e K door) {gE gP : Leg P}
    {x : EvmLeg} (zk : batch gE.proof = some x) (legs : e.legs = [gE, gP]) (apart : gE.key ≠ gP.key)
    {vE vP : VkAccount} (aE : SolanaSquared.get gE.key s.accounts = some (.vk vE)) (aP : SolanaSquared.get gP.key s.accounts = some (.vk vP))
    {S : State} {q : BitVec 64} {T : Nat} (evm : EvmVkAccount K vE S q T name)
    (kP : vP.vk = Z.vk) (one : Z.asset = K.asset) (token : K.asset ≠ native) {p : P} (ran : e.evidence = .bytecode p)
    (writes : e.writes ≠ []) :
    ∃ (d : ByteArray) (y : PoolLeg) (b b' : Nat) (up : BitVec 64), SvmRan K door (SolanaSquared.statementOf s e) d ∧
      EvmShown K (vE.states e.tx s.slot gE) x name ∧ PoolShown Z (vP.states e.tx s.slot gP) y ∧ b' ≤ b ∧ K.unit * (b - b') = u256At d 31152 ∧
      SvmDebit K s s' e d b b' ∧ gE.deltas = [⟨K.asset, up⟩] ∧
      SolanaSquared.get gE.key s'.accounts = some (.vk (vE.after gE)) ∧
      net (vE.after gE).port K.asset = net vE.port K.asset + up.toInt ∧
      flowOf K.slot x.transfers = K.unit * up.toInt ∧
      (b - b' : Int) + y.out.toNat = up.toInt + net (amounts e.exits) K.asset ∧
      (Broken K x S q name ∨
        let S' := runs K.token x.transfers S
        Batch (tokenStore S K.token) x.transfers (tokenStore S' K.token) ∧
        EvmVkAccount K (vE.after gE) S' (q + 1#64) T name ∧
        ((tokenStore S' K.token K.slot).toNat : Int) =
          (tokenStore S K.token K.slot).toNat - K.unit * up.toInt ∧
        (net (amounts e.exits) K.asset ≤ (b - b' : Int) + y.out.toNat →
          0 ≤ up.toInt ∧ (tokenStore S' K.token K.slot).toNat + K.unit * up.toInt.toNat =
            (tokenStore S K.token K.slot).toNat)) := by
  obtain ⟨_, ev, l, written, l', ew, el, bal, _, hs⟩ := SolanaSquared.clear_some (SolanaSquared.exec_clears h).2
  have nd : (e.legs.map (·.key)).Nodup := by rw [legs]; simp [apart]
  obtain ⟨okE, nowE⟩ := legs_at _ el nd gE (by rw [legs]; simp) vE (SolanaSquared.writeAll_vk _ ew aE)
  obtain ⟨okP, _⟩ := legs_at _ el nd gP (by rw [legs]; simp) vP (SolanaSquared.writeAll_vk _ ew aP)
  rw [evm.key] at okE
  rw [kP] at okP
  have hx := checks.evm _ _ _ zk okE
  obtain ⟨y, hy⟩ := checks.pool _ _ okP
  have ev := ev.resolve_left writes
  rw [ran] at ev
  obtain ⟨d, hd⟩ := program _ ev
  obtain ⟨k, n, n', b, b', z, z', hb, ha, e1, e2⟩ := hd.accounts
  obtain ⟨le, paid⟩ := svm_pays hd e1 e2
  obtain ⟨up, dE, flow, _⟩ := hx.moved
  have dE : gE.deltas = [⟨K.asset, up⟩] := dE
  have dP : gP.deltas = [⟨Z.asset, -y.out⟩] := hy.deltas
  have acc : s'.accounts = l' := by rw [hs]
  have port : net (vE.after gE).port K.asset = net vE.port K.asset + up.toInt := by
    simp only [VkAccount.after, SolanaSquared.net_adjust, dE, ofDeltas, List.map_cons, List.map_nil, net, ite_true, Int.add_zero]
  have debit := svm_debit ew (acc ▸ el) hd hb ha e1 e2
  have ha : e.writes = [(k, .svm n' (some (K.asset, b')) z')] := ha
  have hb : e.writes.map (fun w => (w.1, SolanaSquared.get w.1 s.accounts)) = [(k, some (.svm n (some (K.asset, b)) z))] := hb
  rw [ha] at hb ew
  simp only [List.map_cons, List.map_nil, List.cons.injEq, Prod.mk.injEq, true_and, and_true] at hb
  have hw : net written K.asset = (b' : Int) - b := by
    simp only [SolanaSquared.writeAll] at ew
    split at ew
    · cases ew
    rename_i l₁ w e₁
    simp only [Option.some.injEq, Prod.mk.injEq] at ew
    obtain ⟨-, rfl⟩ := ew
    unfold SolanaSquared.write at e₁
    split at e₁
    · simp only [Option.some.injEq, Prod.mk.injEq] at e₁
      obtain ⟨-, rfl⟩ := e₁
      rw [hb, SolanaSquared.net_append, SolanaSquared.net_append, SolanaSquared.net_neg]
      simp only [SolanaSquared.heldBy, Option.map_some, Option.getD_some, SolanaSquared.Account.holds, net, Ne.symm token, ite_false, ite_true]
      omega
    · cases e₁
  have t := SolanaSquared.balanced_net bal K.asset
  have o := out_toInt hy.small.1 hy.small.2
  simp only [SolanaSquared.flow, legs, List.flatMap_cons, List.flatMap_nil, List.append_nil, SolanaSquared.net_append, hw, dE, dP, one, ofDeltas,
    List.map_cons, List.map_nil, net, ite_true, Ne.symm token, ite_false, o] at t
  have funds : (b - b' : Int) + y.out.toNat = up.toInt + net (amounts e.exits) K.asset := by omega
  refine ⟨d, y, b, b', up, hd, hx, hy, le, paid, debit, dE, acc ▸ nowE, port, flow.symm, funds, ?_⟩
  rcases evm.after hx with bad | ⟨run, next⟩
  · exact .inl bad
  have delta := (batch_moves run evm.backed.within K.slot).2
  rw [← flow] at delta
  refine .inr ⟨run, next, delta, fun funded => ?_⟩
  have pos : 0 ≤ up.toInt := by omega
  have units : ((K.unit * up.toInt.toNat : Nat) : Int) = K.unit * up.toInt := by
    rw [Int.natCast_mul, Int.toNat_of_nonneg pos]
  exact ⟨pos, by omega⟩

/-- **One side refused and nothing is done.** The kernel answers with a state or with none, and with none the ledger is as it was. It is none when: the
evidence for Solana's writes is refused; or the proof of any leg is, on the account as it was; or a leg would leave its account short of an asset; or the
three do not add up. -/
theorem one_refused_none_done {cfg : Config} {be : Backend P} {s : L2State} {e : Exec P} (apart : (e.legs.map (·.key)).Nodup)
    (bad : (e.writes ≠ [] ∧ SolanaSquared.evidenceOk be (SolanaSquared.statementOf s e) e.evidence = false) ∨
      (∃ g ∈ e.legs, ∃ v, SolanaSquared.get g.key s.accounts = some (.vk v) ∧
        (be.leg v.vk (v.states e.tx s.slot g) g.proof = false ∨
          ∃ a, SolanaSquared.isHomeSubAsset cfg g.key a = false ∧ net (v.after g).port a < 0)) ∨
      ∃ a, ∀ l written, SolanaSquared.writeAll cfg s.accounts e.writes = some (l, written) → net (SolanaSquared.flow e written) a ≠ 0) :
    SolanaSquared.apply cfg be s (.exec e) = none := by
  cases h : SolanaSquared.apply cfg be s (.exec e) with
  | none => rfl
  | some s' =>
    exfalso
    obtain ⟨_, ev, l, written, l', ew, el, bal, _, _⟩ := SolanaSquared.clear_some (SolanaSquared.exec_clears h).2
    rcases bad with ⟨w, no⟩ | ⟨g, m, v, at_, no⟩ | ⟨a, no⟩
    · rw [ev.resolve_left w] at no; cases no
    · have at' := SolanaSquared.writeAll_vk _ ew at_
      obtain ⟨ok, now⟩ := legs_at _ el apart g m v at'
      rcases no with no | ⟨a, home, neg⟩
      · rw [ok] at no; cases no
      · have := SolanaSquared.net_nonneg_of_portSolvent home (legs_solvent _ el apart g m v at')
        omega
    · exact no l written ew (SolanaSquared.balanced_net bal a)

/-! ## Out of a frozen vault, alone -/

/-- What a holder shows a vault that has frozen: the count and the state's trie that the account's commitment opens to, the token's account in it and the
storage's trie, both with nothing opened but one path, and its balance. -/
structure Leaving where
  seq : BitVec 64
  state : Node
  nonce : Nat
  balance : Nat
  codeHash : Raw
  storage : Node
  holder : Address
  destination : Digest
  value : Nat

def Leaving.slot (x : Leaving) : U256 := balanceSlot x.holder.toU256

/-- What a holder that leaves signs: the frozen commitment, whom the vault pays, and its balance. -/
def Terms.exitMessage (K : Terms) (frozen to : Digest) (value : Nat) : Raw :=
  exitTag ++ (le8 K.chain ++ (K.token.toBytes ++ (frozen.toLeBytes ++ (to.toLeBytes ++ value.toU256.toBytes))))

/-- **What the vault checks of a holder's showing**: hashes of the nodes shown, from the frozen commitment down to one word, and the holder's signature.
It asks nothing of who ran the ledger. -/
structure LeavingShown (K : Terms) (frozen to : Digest) (x : Leaving) : Prop where
  opens : frozen = K.commit (rootOf x.state) x.seq
  state : Wf true x.state ∧ x.state.isStub = false
  account : x.state.get (addrKey K.token) = some (some (acctVal x.nonce x.balance (rootOf x.storage) x.codeHash))
  sized : x.nonce < 2 ^ 256 ∧ x.balance < 2 ^ 256 ∧ x.codeHash.length = 32
  storage : Wf true x.storage ∧ x.storage.isStub = false
  word : x.storage.get (slotKey x.slot.toNat) = some (cell x.value) ∧ x.value < 2 ^ 256
  other : x.slot ≠ K.slot
  payee : x.destination = to
  signed : SignedBy (K.exitMessage frozen to x.value) x.holder

/-- What is hashed with Keccak-256 when a showing is read against the state `S`. -/
def leaveSeen (K : Terms) (S : State) (x : Leaving) : List Raw :=
  (x.slot.toBytes :: stateBytes S) ++ ((x.state.nodes ++ (stateTrie S).nodes) ++ (x.storage.nodes ++ (storTrie (S.get K.token).storage).nodes))

/-- A hash is broken at inputs that are named: the commitment's two openings, or two of the byte strings of `leaveSeen`. -/
def LeaveBroken (K : Terms) (S : State) (q : BitVec 64) (x : Leaving) : Prop :=
  SpongeClash [K.opening (rootOf (stateTrie S)) q, K.opening (rootOf x.state) x.seq] ∨ Clash (leaveSeen K S x)

theorem token_present {K : Terms} {S : State} (h : (S.get K.token).code = code) : ¬ (S.get K.token).isEmpty :=
  fun he => code_ne (by rw [← h]; exact he.1)

theorem token_slots {K : Terms} {S : State} (h : (S.get K.token).code = code) : ∀ y ∈ slotBytes (S.get K.token).storage, y ∈ stateBytes S :=
  fun _ hy => List.mem_append_right _ (List.mem_flatMap.2 ⟨_, state_mem_toList (token_present h), hy⟩)

/-- **A showing is of the holder's balance**, in the state that the frozen commitment is of. -/
theorem leaving_is_the_balance {K : Terms} {v : VkAccount} {S : State} {q : BitVec 64} {T : Nat} (a : EvmVkAccount K v S q T) {to : Digest} {x : Leaving}
    (h : LeavingShown K v.commitment to x) : x.value = (tokenStore S K.token x.slot).toNat ∨ LeaveBroken K S q x := by
  rcases commit_inj (a.opens.symm.trans h.opens) with ⟨_, hr⟩ | c
  rotate_left
  · exact .inr (.inl c)
  by_cases nb : Clash (leaveSeen K S x)
  · exact .inr (.inr nb)
  left
  have inS : ∀ y ∈ stateBytes S, y ∈ leaveSeen K S x := fun y hy => List.mem_append_left _ (List.mem_cons_of_mem _ hy)
  have hH := holds_of S a.present fun c => nb (c.mono inS)
  have r1 := refines_in nb h.state.1 (canonRoot_wf hH.1 (by decide) (holds_vals hH)) h.state.2
    (fun y hy => List.mem_append_right _ (List.mem_append_left _ (List.mem_append_left _ hy)))
    (fun y hy => List.mem_append_right _ (List.mem_append_left _ (List.mem_append_right _ hy))) hr.symm
  have hg := refines_get r1 _ _ h.account
  obtain ⟨u, hu, hau⟩ := hH.2.2.1 _ (token_present a.runs_weth)
  rw [hg] at hu
  cases hu
  obtain ⟨_, _, ⟨T', hT', hrT⟩, _⟩ := acctHeld_fields h.sized.1 h.sized.2.1 (kec_length _) h.sized.2.2 hau
  have hstor : StorageTrie (storTrie (S.get K.token).storage) (S.get K.token).storage :=
    storageTrie_of _ fun c => nb (c.mono fun y hy => inS y (token_slots a.runs_weth y hy))
  obtain rfl := storageTrie_unique hT' hstor
  have r2 := refines_in nb h.storage.1 (canonRoot_wf hstor.1 (by decide) (storageTrie_vals hstor)) h.storage.2
    (fun y hy => List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ hy)))
    (fun y hy => List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ hy))) hrT.symm
  have h1 := storageTrie_get_in nb hstor (x := x.slot) (List.mem_append_left _ (List.mem_cons_self ..))
    fun y hy => inS y (token_slots a.runs_weth y hy)
  rw [refines_get r2 _ _ h.word.1] at h1
  exact BlockTrie.cell_inj (Option.some.inj h1) h.word.2 (U256.toNat_lt _)

/-- **A holder makes its showing from the state alone**: with the state that the commitment is of, or no more of it than two paths, and its own
signature. -/
theorem holder_can_show {K : Terms} {v : VkAccount} {S : State} {q : BitVec 64} {T : Nat} (a : EvmVkAccount K v S q T) {to : Digest} {holder : Address}
    (other : balanceSlot holder.toU256 ≠ K.slot)
    (signed : SignedBy (K.exitMessage v.commitment to (tokenStore S K.token (balanceSlot holder.toU256)).toNat) holder) :
    (∃ x, LeavingShown K v.commitment to x ∧ x.holder = holder ∧ x.value = (tokenStore S K.token (balanceSlot holder.toU256)).toNat) ∨
      Clash ((balanceSlot holder.toU256).toBytes :: stateBytes S) := by
  by_cases nb : Clash ((balanceSlot holder.toU256).toBytes :: stateBytes S)
  · exact .inr nb
  left
  have inS : ∀ y ∈ stateBytes S, y ∈ (balanceSlot holder.toU256).toBytes :: stateBytes S := fun y hy => List.mem_cons_of_mem _ hy
  have hH := holds_of S a.present fun c => nb (c.mono inS)
  have w1 := canonRoot_wf hH.1 (by decide) (holds_vals hH)
  obtain ⟨u, hu, r, ⟨T', hT', hrT⟩, rfl⟩ := hH.2.2.1 _ (token_present a.runs_weth)
  have w2 := canonRoot_wf hT'.1 (by decide) (storageTrie_vals hT')
  have h1 := storageTrie_get_in nb hT' (x := balanceSlot holder.toU256) (List.mem_cons_self ..) fun y hy => inS y (token_slots a.runs_weth y hy)
  refine ⟨⟨q, pathOf (stateTrie S) (addrKey K.token), (S.get K.token).nonce.toNat, (S.get K.token).balance.toNat,
    kec (S.get K.token).code.data.toList, pathOf T' (slotKey (balanceSlot holder.toU256).toNat), holder, to,
    (tokenStore S K.token (balanceSlot holder.toU256)).toNat⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_, other, rfl, signed⟩, rfl, rfl⟩
  · rw [pathOf_root w1]; exact a.opens
  · exact ⟨pathOf_wf w1 _, pathOf_open w1 _⟩
  · rw [pathOf_get w1, hu, pathOf_root w2, hrT]
  · exact ⟨Nat.lt_trans (S.get K.token).nonce.toNat_lt_size (by decide), U256.toNat_lt _, kec_length _⟩
  · exact ⟨pathOf_wf w2 _, pathOf_open w2 _⟩
  · exact ⟨(pathOf_get w2 _).trans h1, U256.toNat_lt _⟩

/-- Frozen slots and aggregate payout, as in `Frozen::take`. The credit ledger records the
units returned to the caller for each signed destination. -/
structure Left where
  marks : List U256
  paid : Nat
  credit : Digest → Nat

def Left.pay (F : Left) (x : Leaving) (amount : Nat) : Left :=
  ⟨x.slot :: F.marks, F.paid + amount,
    fun recipient => if recipient = x.destination then F.credit recipient + amount else F.credit recipient⟩

/-- Pay the integer quotient, marking the slot even for a zero payout. -/
def takes (K : Terms) (port : Nat) (F : Left) (x : Leaving) : Option Left :=
  if x.slot ∉ F.marks ∧ F.paid + x.value / K.unit ≤ port then
    some (F.pay x (x.value / K.unit))
  else none

def leaveAll (K : Terms) (port : Nat) : Left → List Leaving → Option Left
  | F, [] => some F
  | F, x :: xs => (takes K port F x).bind fun G => leaveAll K port G xs

/-- The holders who left: each once, none the reserve, and paid together no more than they had. -/
def Behind (K : Terms) (S : State) (F : Left) : Prop :=
  ∃ hs : List Address, F.marks = slotsOf hs ∧ (slotsOf hs).Nodup ∧ K.slot ∉ slotsOf hs ∧ K.unit * F.paid ≤ sumOf (tokenStore S K.token) (slotsOf hs)

/-- Base units left over from the marked slots. This is computed from the frozen state
and the payout counter, with no additional field in the vault. -/
def Left.retained (F : Left) (K : Terms) (S : State) : Nat :=
  sumOf (tokenStore S K.token) F.marks - K.unit * F.paid

theorem Behind.total {K : Terms} {S : State} {F : Left} (b : Behind K S F) :
    K.unit * F.paid + F.retained K S = sumOf (tokenStore S K.token) F.marks := by
  obtain ⟨hs, hm, _, _, le⟩ := b
  rw [Left.retained, hm]
  exact Nat.add_sub_of_le le

/-- **The vault can pay whoever comes next.** After any holders left, the port has what one more is owed. -/
theorem takes_next {K : Terms} {v : VkAccount} {S : State} {q : BitVec 64} {T port : Nat} (a : EvmVkAccount K v S q T) (has : net v.port K.asset ≤ port)
    {F : Left} (b : Behind K S F) {x : Leaving} (other : x.slot ≠ K.slot) (bal : x.value = (tokenStore S K.token x.slot).toNat) (new : x.slot ∉ F.marks) :
    ∃ G, takes K port F x = some G ∧ Behind K S G := by
  obtain ⟨hs, hm, nd, away, paid⟩ := b
  have nd' : (slotsOf (x.holder :: hs)).Nodup := by
    rw [hm] at new
    exact List.nodup_cons.2 ⟨new, nd⟩
  have away' : K.slot ∉ slotsOf (x.holder :: hs) := by
    simp only [slotsOf, List.map_cons, List.mem_cons, not_or]; exact ⟨Ne.symm other, away⟩
  have cover := a.backed.holders (x.holder :: hs) nd' away'
  have total : sumOf (tokenStore S K.token) (slotsOf (x.holder :: hs)) = x.value + sumOf (tokenStore S K.token) (slotsOf hs) := by
    rw [bal]; rfl
  have mono : (K.unit : Int) * net v.port K.asset ≤ K.unit * port := Int.mul_le_mul_of_nonneg_left has (Int.natCast_nonneg _)
  have div := Nat.mul_div_le x.value K.unit
  have step : K.unit * (F.paid + x.value / K.unit) ≤ sumOf (tokenStore S K.token) (slotsOf (x.holder :: hs)) := by
    rw [Nat.mul_add, total]; omega
  have fits : F.paid + x.value / K.unit ≤ port := by
    refine Nat.le_of_mul_le_mul_left (Nat.le_trans step ?_) K.unit_pos
    have : ((sumOf (tokenStore S K.token) (slotsOf (x.holder :: hs)) : Nat) : Int) ≤ ((K.unit * port : Nat) : Int) := by
      rw [Int.natCast_mul]; exact Int.le_trans cover mono
    exact Int.ofNat_le.1 this
  exact ⟨_, ite_eq_left ⟨new, fits⟩, x.holder :: hs, by simp only [Left.pay, hm]; rfl, nd', away', step⟩

theorem takes_some {K : Terms} {port : Nat} {F G : Left} {x : Leaving} (h : takes K port F x = some G) :
    x.slot ∉ F.marks ∧ F.paid + x.value / K.unit ≤ port ∧ G = F.pay x (x.value / K.unit) := by
  unfold takes at h
  split at h
  · rename_i c; exact ⟨c.1, c.2, (Option.some.inj h).symm⟩
  · cases h

/-- For the Rust field widths, the floor payout passes `Frozen::take`'s `small` check,
the conversion of the quotient to u64 and the checked addition. Positivity of `unit`
is already part of the account terms. -/
theorem takes_word_bounds {K : Terms} {port : Nat} {F G : Left} {x : Leaving}
    (t : takes K port F x = some G) (unitFits : K.unit < 2 ^ 64) (portFits : port < 2 ^ 64) :
    x.value < 2 ^ 128 ∧ x.value / K.unit < 2 ^ 64 ∧ F.paid + x.value / K.unit < 2 ^ 64 := by
  have total := Nat.lt_of_le_of_lt (takes_some t).2.1 portFits
  have q : x.value / K.unit < 2 ^ 64 := by omega
  have bound : x.value < K.unit * (x.value / K.unit + 1) := by
    rw [Nat.mul_add, Nat.mul_one]
    have parts := Nat.div_add_mod x.value K.unit
    have rem := Nat.mod_lt x.value K.unit_pos
    omega
  have fits : K.unit * (x.value / K.unit + 1) ≤ 2 ^ 64 * 2 ^ 64 :=
    Nat.mul_le_mul unitFits.le q
  exact ⟨Nat.lt_of_lt_of_le bound fits, q, total⟩

/-- Each marked slot adds exactly its own remainder to the retained total. -/
theorem takes_retained {K : Terms} {port : Nat} {S : State} {F G : Left} {x : Leaving}
    (before : Behind K S F) (after : Behind K S G) (bal : x.value = (tokenStore S K.token x.slot).toNat)
    (t : takes K port F x = some G) :
    G.retained K S = F.retained K S + x.value % K.unit := by
  obtain ⟨_, _, rfl⟩ := takes_some t
  have pre := before.total
  have post := after.total
  change K.unit * (F.paid + x.value / K.unit) + (F.pay x (x.value / K.unit)).retained K S =
    (tokenStore S K.token x.slot).toNat + sumOf (tokenStore S K.token) F.marks at post
  rw [Nat.mul_add, ← bal] at post
  have parts := Nat.div_add_mod x.value K.unit
  omega

/-- Only the signed recipient gets the quotient. Its value in base units plus the
remainder is the full balance, and the remainder is strictly smaller than a unit. -/
theorem takes_credit {K : Terms} {port : Nat} {F G : Left} {x : Leaving} {frozen to : Digest}
    (shown : LeavingShown K frozen to x) (t : takes K port F x = some G) :
    G.paid ≤ port ∧ G.paid = F.paid + x.value / K.unit ∧ G.credit to = F.credit to + x.value / K.unit ∧
    K.unit * (G.credit to - F.credit to) + x.value % K.unit = x.value ∧ x.value % K.unit < K.unit ∧
    (K.unit ∣ x.value → K.unit * (G.credit to - F.credit to) = x.value) ∧
    ∀ other, other ≠ to → G.credit other = F.credit other := by
  obtain ⟨_, fits, rfl⟩ := takes_some t
  have credit : (F.pay x (x.value / K.unit)).credit to = F.credit to + x.value / K.unit :=
    ite_eq_left shown.payee.symm
  refine ⟨fits, rfl, credit, ?_, Nat.mod_lt _ K.unit_pos, ?_, ?_⟩
  · rw [credit, Nat.add_sub_cancel_left, Nat.div_add_mod]
  · rw [credit, Nat.add_sub_cancel_left]
    exact fun whole => Nat.mul_div_cancel' whole
  · intro other ne
    exact ite_eq_right fun eq => ne (eq.trans shown.payee)

theorem leaveAll_behind {K : Terms} {v : VkAccount} {S : State} {q : BitVec 64} {T port : Nat} (a : EvmVkAccount K v S q T)
    (has : net v.port K.asset ≤ port) : ∀ (xs : List Leaving) {F G : Left}, (∀ x ∈ xs, ∃ to, LeavingShown K v.commitment to x) → Behind K S F →
      leaveAll K port F xs = some G → Behind K S G ∨ ∃ x ∈ xs, LeaveBroken K S q x
  | [], _, _, _, b, h => by obtain rfl := Option.some.inj h; exact .inl b
  | x :: xs, F, G, shown, b, h => by
    simp only [leaveAll, Option.bind_eq_some_iff] at h
    obtain ⟨F₁, t, h⟩ := h
    obtain ⟨to, sh⟩ := shown x (List.mem_cons_self ..)
    rcases leaving_is_the_balance a sh with bal | br
    rotate_left
    · exact .inr ⟨x, List.mem_cons_self .., br⟩
    obtain ⟨G', t', b'⟩ := takes_next a has b sh.other bal (takes_some t).1
    obtain rfl := Option.some.inj (t.symm.trans t')
    exact (leaveAll_behind a has xs (fun y m => shown y (List.mem_cons_of_mem _ m)) b' h).imp_right
      fun ⟨y, m, br⟩ => ⟨y, List.mem_cons_of_mem _ m, br⟩

/-- A holder who has not left can exit after any earlier holders, using two trie paths
and its own signature. The signed recipient gets the floor of the balance in ledger units.
The remaining base units stay in the vault, including for a sub-unit balance. The only
exceptions are hash failures in an earlier showing or the holder's state. -/
theorem holder_leaves_alone {K : Terms} {v : VkAccount} {S : State} {q : BitVec 64} {T port : Nat} (a : EvmVkAccount K v S q T)
    (has : net v.port K.asset ≤ port) {before : List Leaving} (shown : ∀ x ∈ before, ∃ to, LeavingShown K v.commitment to x) {F : Left}
    (left : leaveAll K port ⟨[], 0, fun _ => 0⟩ before = some F) {to : Digest} {holder : Address} (other : balanceSlot holder.toU256 ≠ K.slot)
    (stays : balanceSlot holder.toU256 ∉ F.marks)
    (signed : SignedBy (K.exitMessage v.commitment to (tokenStore S K.token (balanceSlot holder.toU256)).toNat) holder) :
    (∃ x G, LeavingShown K v.commitment to x ∧ x.holder = holder ∧ x.destination = to ∧
      x.value = (tokenStore S K.token (balanceSlot holder.toU256)).toNat ∧
      takes K port F x = some G ∧ Behind K S G ∧ G.marks = balanceSlot holder.toU256 :: F.marks ∧
      G.retained K S = F.retained K S + (tokenStore S K.token (balanceSlot holder.toU256)).toNat % K.unit ∧
      G.paid ≤ port ∧ G.paid = F.paid + (tokenStore S K.token (balanceSlot holder.toU256)).toNat / K.unit ∧
      G.credit to = F.credit to + (tokenStore S K.token (balanceSlot holder.toU256)).toNat / K.unit ∧
      K.unit * (G.credit to - F.credit to) + (tokenStore S K.token (balanceSlot holder.toU256)).toNat % K.unit =
        (tokenStore S K.token (balanceSlot holder.toU256)).toNat ∧
      (tokenStore S K.token (balanceSlot holder.toU256)).toNat % K.unit < K.unit ∧
      (K.unit ∣ (tokenStore S K.token (balanceSlot holder.toU256)).toNat →
        K.unit * (G.credit to - F.credit to) = (tokenStore S K.token (balanceSlot holder.toU256)).toNat) ∧
      ∀ other, other ≠ to → G.credit other = F.credit other) ∨
    (∃ x ∈ before, LeaveBroken K S q x) ∨ Clash ((balanceSlot holder.toU256).toBytes :: stateBytes S) := by
  have none_left : Behind K S ⟨[], 0, fun _ => 0⟩ :=
    ⟨[], rfl, List.nodup_nil, List.not_mem_nil, (Nat.mul_zero _).le⟩
  rcases leaveAll_behind a has before shown none_left left with b | br
  rotate_left
  · exact .inr (.inl br)
  rcases holder_can_show a other signed with ⟨x, sh, who, val⟩ | c
  rotate_left
  · exact .inr (.inr c)
  have at_ : x.slot = balanceSlot holder.toU256 := by unfold Leaving.slot; rw [who]
  obtain ⟨G, t, safe⟩ := takes_next a has b (at_ ▸ other) (at_ ▸ val) (at_ ▸ stays)
  have dust := takes_retained b safe (at_ ▸ val) t
  rw [val] at dust
  have payment := takes_credit sh t
  rw [val] at payment
  have marks : G.marks = balanceSlot holder.toU256 :: F.marks := by
    rw [(takes_some t).2.2, ← at_]
    rfl
  exact .inl ⟨x, G, sh, who, sh.payee, val, t, safe, marks, dust, payment⟩

theorem leaveAll_marks {K : Terms} {port : Nat} : ∀ (xs : List Leaving) {F G : Left}, leaveAll K port F xs = some G → ∀ y ∈ F.marks, y ∈ G.marks
  | [], _, _, h => by obtain rfl := Option.some.inj h; exact fun _ m => m
  | x :: xs, F, G, h => by
    simp only [leaveAll, Option.bind_eq_some_iff] at h
    obtain ⟨F₁, t, h⟩ := h
    intro y m
    refine leaveAll_marks xs h y ?_
    rw [(takes_some t).2.2]; exact List.mem_cons_of_mem _ m

/-- **No balance leaves twice**, whatever the vault took in between. -/
theorem no_balance_leaves_twice {K : Terms} {port : Nat} {F G H : Left} {x y : Leaving} (t : takes K port F x = some G) {xs : List Leaving}
    (more : leaveAll K port G xs = some H) (again : y.slot = x.slot) : takes K port H y = none := by
  have here : x.slot ∈ G.marks := by
    rw [(takes_some t).2.2]
    exact List.mem_cons_self
  have m : y.slot ∈ H.marks := by
    rw [again]
    exact leaveAll_marks xs more _ here
  exact ite_eq_right fun c => c.1 m

/-! ## One transaction that the kernel runs

A payer on Solana sends 7 units by trjitt's program, on the runtime's input of `Weth9Solana` (`sampleInput`: the payer has 100). Notes of the pool pay 53.
Ethereum's side is a state of one account, WETH9's bytes with a supply of 1,000 at the reserve, and its reserve sends 60 to a holder. The fee is 5 lamports.

What is run: the kernel, trjitt's program, and the token's code in Jaune (`Weth9.Batch`), from the state that the account's commitment is of. What is not here
is an assignment of the two legs' circuits: the backend is a table of the statements of this transaction, and says so of nothing else. -/

namespace Example
open Dreggference.Evm.Weth9Solana (sampleInput sampleWords sampleBase sample_rd sample_get sample_u256At sampleBase_size sampleBase_get9
  sampleBase_get10344 sampleBase_get20744 writeAll_size)

def K : Terms := ⟨8453#64, Nat.toAddress 0xC02aaA39b223FE8D0A0e5C4F27eAD9083C756Cc2, Nat.toAddress 0x10, 7#64, 1, by decide, none⟩
def holder : Address := Nat.toAddress 0x20

def S : State :=
  State.set (∅ : State) K.token { nonce := 1, balance := 0, storage := Storage.set Storage.empty K.slot (Nat.toU256 1000), code := code }

/-- The reserve sends the holder what the ledger's side brings. -/
def ts : List Xfer := [⟨K.reserve, holder, Nat.toU256 60⟩]

theorem S_token : S.get K.token = { nonce := 1, balance := 0, storage := Storage.set Storage.empty K.slot (Nat.toU256 1000), code := code } :=
  State.get_set_self ..

theorem S_store_reserve : tokenStore S K.token K.slot = Nat.toU256 1000 := by
  unfold tokenStore; rw [S_token]; exact Storage.get_set_self ..

theorem S_store_other (x : U256) (h : x ≠ K.slot) : tokenStore S K.token x = 0 := by
  unfold tokenStore
  rw [S_token]
  exact (Storage.get_set_ne _ (Ne.symm h) _).trans (by simp [Storage.get, Storage.empty])

theorem S_present : StateInv.NoEmpty S := by
  intro a acc ha
  unfold S at ha
  rw [State.getElem?_set] at ha
  split at ha
  · split at ha
    · cases ha
    · cases ha; exact fun he => code_ne he.1
  · simp at ha

theorem holder_apart : balanceSlot holder.toU256 ≠ K.slot := by decide +kernel

/-- The transfer runs the deployed bytes, and moves 60 out of the reserve. -/
theorem ts_ran : Batch (tokenStore S K.token) ts (tokenStore (runs K.token ts S) K.token) ∧ flowOf K.slot ts = 60 := by
  have hf : (Nat.toU256 60).toNat ≤ (tokenStore S K.token K.slot).toNat := by rw [S_store_reserve]; decide +kernel
  refine ⟨.cons hf (transfer_ran ⟨K.reserve, holder, Nat.toU256 60⟩ _ hf) ?_, ?_⟩
  · have e : tokenStore (runs K.token ts S) K.token = (⟨K.reserve, holder, Nat.toU256 60⟩ : Xfer).move (tokenStore S K.token) := run1_store _ _ _
    rw [e]; exact .nil _
  · have a : (⟨K.reserve, holder, Nat.toU256 60⟩ : Xfer).a = K.slot := rfl
    have b : (⟨K.reserve, holder, Nat.toU256 60⟩ : Xfer).b ≠ K.slot := holder_apart
    simp only [ts, flowOf, outOf, a, b, ite_true, ite_false]
    decide +kernel

/-- The account of Ethereum's state on the ledger, before. -/
def account : VkAccount := ⟨K.vk, none, K.commit (rootOf (stateTrie S)) 0#64, [], 0⟩

theorem account_is : EvmVkAccount K account S 0#64 1000 where
  key := rfl
  opens := rfl
  present := S_present
  runs_weth := by rw [S_token]
  backed := by
    have b := backed_at_first (reserve := K.reserve) (unit := K.unit) (S := tokenStore S K.token) S_store_other
    have e : (tokenStore S K.token (balanceSlot K.reserve.toU256)).toNat = 1000 := by
      rw [show balanceSlot K.reserve.toU256 = K.slot from rfl, S_store_reserve]; decide +kernel
    rw [e] at b; exact b

/-- The run of trjitt's program. -/
theorem svm_ran : wethBytes sampleInput = .ok (credited sampleInput) ∧ 31216 ≤ sampleInput.size ∧ u256At sampleInput 20832 = 2 ∧
    u256At sampleInput 10464 = 100 ∧ u256At (credited sampleInput) 10464 = 93 := by
  have size : 31216 ≤ sampleInput.size := by rw [sampleInput, writeAll_size, sampleBase_size]
  have h1 : u256At sampleInput 10464 = 100 := (sample_u256At 10464 100 0 0 0).trans (by decide +kernel)
  have h2 : u256At sampleInput 31152 = 7 := (sample_u256At 31152 7 0 0 0).trans (by decide +kernel)
  have h3 : u256At sampleInput 20832 = 2 := (sample_u256At 20832 2 0 0 0).trans (by decide +kernel)
  have funds : u256At sampleInput 31152 ≤ u256At sampleInput 10464 := by rw [h1, h2]; decide
  refine ⟨(Trjitt.Compile.Weth.wethBytes_ok_iff _ _).2 ⟨⟨sample_rd 0 3, ?_, sample_rd 88 0, ?_, sample_rd 10424 64, ?_, sample_rd 20824 64,
    sample_rd 31144 32, ?_, ?_, ?_, ?_, funds⟩, rfl⟩, size, h3, h1, ?_⟩
  · rw [sample_get 9, sampleBase_get9]; decide
  · rw [sample_get 10344, sampleBase_get10344]
  · rw [sample_get 20744, sampleBase_get20744]
  · rw [sample_rd 16 1, sample_rd 10432 1]
  · rw [sample_rd 24 0, sample_rd 10440 0]
  · rw [sample_rd 32 0, sample_rd 10448 0]
  · rw [sample_rd 40 0, sample_rd 10456 0]
  · rw [Trjitt.Compile.Weth.credited_src _ size funds, h1, h2]

def payer : Digest := 1#400
def evmKey : Digest := 2#400
def poolKey : Digest := 4#400

/-- The statements of this transaction, and the keys they are under. -/
def table (kE kP c c' p p' : Digest) : Backend Unit where
  builtin _ _ := false
  bytecode st _ := decide (st.before = [(payer, some (.svm 50 (some (7#64, 100)) 0#400))] ∧ st.after = [(payer, .svm 45 (some (7#64, 93)) 0#400)])
  leg vk st _ := decide (st.key = evmKey ∧ vk = kE ∧ st.before = c ∧ st.after = c' ∧ st.deltas = [⟨7#64, 60#64⟩]) ||
    decide (st.key = poolKey ∧ vk = kP ∧ st.before = p ∧ st.after = p' ∧ st.deltas = [⟨7#64, -53#64⟩])
  handover _ _ _ _ _ _ := false
  floor _ _ _ := false

def cfg : Config where
  bridged a := a == 7#64
  assetOf _ := 0#64
  deposits := []
  empty := 0#400
  names tx := if tx = 9#400 then some [payer, evmKey, poolKey] else none
  handoverTx _ _ _ := 0#400
  home _ _ _ _ := 0#400

def ledger (kE kP c p : Digest) : L2State where
  accounts := [(payer, .svm 50 (some (7#64, 100)) 0#400), (evmKey, .vk ⟨kE, none, c, [], 0⟩), (poolKey, .vk ⟨kP, none, p, [(7#64, 500)], 0⟩)]
  registry := []
  vault := [(7#64, 600)]
  fees := 0
  inbox := 0
  done := []
  bondPool := 0
  slot := 3

def ledger' (kE kP c' p' : Digest) : L2State where
  accounts := [(payer, .svm 45 (some (7#64, 93)) 0#400), (evmKey, .vk ⟨kE, none, c', [(7#64, 60)], 1⟩), (poolKey, .vk ⟨kP, none, p', [(7#64, 447)], 1⟩)]
  registry := []
  vault := [(7#64, 600)]
  fees := 5
  inbox := 0
  done := [9#400]
  bondPool := 0
  slot := 3

/-- The transaction, with what the payer keeps and what the two legs move. -/
def tx (kept : Nat) (up down : BitVec 64) (c' p' : Digest) : Exec Unit :=
  ⟨9#400, [(payer, .svm 45 (some (7#64, kept)) 0#400)], .bytecode (), [⟨evmKey, c', [⟨7#64, up⟩], (), 0⟩, ⟨poolKey, p', [⟨7#64, down⟩], (), 0⟩], [], 5⟩

theorem tx_runs (kE kP c c' p p' : Digest) :
    SolanaSquared.apply cfg (table kE kP c c' p p') (ledger kE kP c p) (.exec (tx 93 60#64 (-53#64) c' p')) = some (ledger' kE kP c' p') := by
  simp [SolanaSquared.apply, SolanaSquared.exec, SolanaSquared.clear, SolanaSquared.Exec.does, SolanaSquared.Exec.touches, SolanaSquared.evidenceOk,
    SolanaSquared.inTurn, SolanaSquared.statementOf, SolanaSquared.writeAll, SolanaSquared.write, SolanaSquared.writable, SolanaSquared.isVk,
    SolanaSquared.legAllCfg, SolanaSquared.legCfg, SolanaSquared.get, SolanaSquared.put, SolanaSquared.VkAccount.states, SolanaSquared.VkAccount.after,
    SolanaSquared.portSolvent, SolanaSquared.inKey, SolanaSquared.adjust, SolanaSquared.bump, SolanaSquared.ofDeltas, SolanaSquared.amounts,
    SolanaSquared.neg, SolanaSquared.heldBy, SolanaSquared.Account.holds, SolanaSquared.balanced, SolanaSquared.solvent, SolanaSquared.flow, SolanaSquared.net,
    SolanaSquared.native, table, cfg, ledger, ledger', tx, payer, evmKey, poolKey]

/-- One side is off by a unit: the payer keeps one more, or Ethereum's holders get one more, or the notes pay one more. -/
theorem tx_refused (kE kP c c' p p' : Digest) :
    SolanaSquared.apply cfg (table kE kP c c' p p') (ledger kE kP c p) (.exec (tx 94 60#64 (-53#64) c' p')) = none ∧
    SolanaSquared.apply cfg (table kE kP c c' p p') (ledger kE kP c p) (.exec (tx 93 61#64 (-53#64) c' p')) = none ∧
    SolanaSquared.apply cfg (table kE kP c c' p p') (ledger kE kP c p) (.exec (tx 93 60#64 (-54#64) c' p')) = none := by
  refine ⟨?_, ?_, ?_⟩ <;>
  simp [SolanaSquared.apply, SolanaSquared.exec, SolanaSquared.clear, SolanaSquared.Exec.does, SolanaSquared.Exec.touches, SolanaSquared.evidenceOk,
    SolanaSquared.inTurn, SolanaSquared.statementOf, SolanaSquared.writeAll, SolanaSquared.write, SolanaSquared.writable, SolanaSquared.isVk,
    SolanaSquared.legAllCfg, SolanaSquared.legCfg, SolanaSquared.get, SolanaSquared.put, SolanaSquared.VkAccount.states, SolanaSquared.VkAccount.after,
    SolanaSquared.portSolvent, SolanaSquared.inKey, SolanaSquared.adjust, SolanaSquared.bump, SolanaSquared.ofDeltas,
    SolanaSquared.neg, SolanaSquared.heldBy, SolanaSquared.Account.holds, 
    SolanaSquared.native, table, cfg, ledger, tx, payer, evmKey, poolKey]

/-- **The three sides in one transaction.** With the account's own key and the commitments of its states before and after: the kernel takes the transaction,
the run on Solana's side is a run, the transfer on Ethereum's side runs the token's bytes, and the account after is again one whose holders are backed, now by
60. The pool side records a 53-unit ledger debit in the example backend. With any one side off by a unit the kernel does nothing. -/
theorem atomic_three_substrate_witness (kP p p' : Digest) :
    let c := K.commit (rootOf (stateTrie S)) 0#64
    let c' := K.commit (rootOf (stateTrie (runs K.token ts S))) 1#64
    let be := table K.vk kP c c' p p'
    let s := ledger K.vk kP c p
    let s' := ledger' K.vk kP c' p'
    SolanaSquared.apply cfg be s (.exec (tx 93 60#64 (-53#64) c' p')) = some s' ∧
      SvmRan K evmKey (SolanaSquared.statementOf s (tx 93 60#64 (-53#64) c' p')) sampleInput ∧
      SvmDebit K s s' (tx 93 60#64 (-53#64) c' p') sampleInput 100 93 ∧
      Batch (tokenStore S K.token) ts (tokenStore (runs K.token ts S) K.token) ∧
      EvmVkAccount K account S 0#64 1000 ∧ SolanaSquared.get evmKey s.accounts = some (.vk account) ∧
      (∃ v, SolanaSquared.get evmKey s'.accounts = some (.vk v) ∧ EvmVkAccount K v (runs K.token ts S) 1#64 1000) ∧
      (∀ a, supply s' a = supply s a) ∧
      SolanaSquared.apply cfg be s (.exec (tx 94 60#64 (-53#64) c' p')) = none ∧
      SolanaSquared.apply cfg be s (.exec (tx 93 61#64 (-53#64) c' p')) = none ∧
      SolanaSquared.apply cfg be s (.exec (tx 93 60#64 (-54#64) c' p')) = none := by
  intro c c' be s s'
  have run : SolanaSquared.apply cfg be s (.exec (tx 93 60#64 (-53#64) c' p')) = some s' := tx_runs ..
  obtain ⟨r1, r2, r3, r4, r5⟩ := svm_ran
  obtain ⟨hB, hflow⟩ := ts_ran
  obtain ⟨w, e⟩ := batch_moves hB account_is.backed.within K.slot
  rw [hflow, S_store_reserve] at e
  have ran : SvmRan K evmKey (SolanaSquared.statementOf s (tx 93 60#64 (-53#64) c' p')) sampleInput :=
    ⟨r2, r1, r3.trans (by decide +kernel), payer, 50, 45, 100, 93, 0#400, 0#400,
      by simp [SolanaSquared.statementOf, tx, s, ledger, SolanaSquared.get]; rfl, rfl, r4, r5⟩
  refine ⟨run, ran, ⟨payer, 50, 45, 0#400, 0#400, ?_, rfl, ?_, r4, r5, svm_pays ran r4 r5⟩, hB, account_is, ?_,
    ⟨⟨K.vk, none, c', [(7#64, 60)], 1⟩, ?_, rfl, rfl, noEmpty_runs _ _ S S_present account_is.runs_weth, ?_, w, ?_⟩, fun a => ?_, tx_refused ..⟩
  · simp [s, ledger, SolanaSquared.get]; rfl
  · simp [s', ledger', SolanaSquared.get, payer, evmKey, poolKey]; rfl
  · simp [s, ledger, SolanaSquared.get, payer, evmKey]; rfl
  · simp [s', ledger', SolanaSquared.get, payer, evmKey]
  · show ((run1 K.token S _).get K.token).code = code
    unfold run1; rw [State.get_set_self]; exact account_is.runs_weth
  · rw [e]
    have : ((Nat.toU256 1000).toNat : Int) = 1000 := by decide +kernel
    rw [this]
    simp [net, K]
  · have := SolanaSquared.apply_conserves run a
    simp only [s, s', ledger, ledger'] at this ⊢
    omega

end Example

#assert_std_axioms debit_toNat sum_debit move_le sum_move_le Within.move move_reserve pieces_length pieces_inj chunk_length batchLen_le
  aside_empty aside_map_getD pathOfKids_length pathOfKids_getD wf_refl wf_opened aside_refines aside_wf pathOf_open address_length
  out_toInt token_present token_slots leaveAll_marks Example.S_token Example.S_store_reserve Example.S_store_other Example.S_present Example.holder_apart
#assert_std_axioms batch_moves Backed.holders backed_at_first digestOf_inj read_is_proved pathOf_refines pathOf_wf pathOf_get pathOf_root opening_inj
  stepName_spec named_commit_inj commit_inj message_inj admitWeth9_iff admitWeth9_emitted admitWeth9_mismatch no_batch_without_pin EvmShown.provenance
  evm_leg_runs EvmVkAccount.after EvmVkAccount.after_step
  pool_leg_pays gate_port gate_owner gated_note_is_a_credential_holders svm_pays svm_debit legs_at legs_solvent
  atomic_exec_sound atomic_svm_evm_pool5_exec_sound atomic_to_the_unit one_refused_none_done leaving_is_the_balance holder_can_show Behind.total takes_next takes_some
  takes_word_bounds takes_retained takes_credit leaveAll_behind
  holder_leaves_alone no_balance_leaves_twice Example.svm_ran Example.ts_ran Example.account_is Example.tx_runs Example.tx_refused
  Example.atomic_three_substrate_witness

end Dreggference.Evm.SolanaSquaredEvmAccount

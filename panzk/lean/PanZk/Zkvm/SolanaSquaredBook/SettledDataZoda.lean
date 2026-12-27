-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredBook.SettledData
import PanZk.Zkvm.SolanaSquaredBook.Follow
import Dsig.Crypto.TensorZoda

/-!
# What survives of the signed data

Cut the interval of length n W both into n rows of width W (total stake)
and, in roster order, into intervals of width n times each seat's stake.
A seat keeps every row it intersects. Only a boundary row can be shared.
Even a small batch with fewer rows than seats works. Count the intersection
widths, never the copies. This argument also works with any allocation
having the same row capacities and stake quotas.

An opening is checked against the addressed X tree of the signed triple.
A false opening is an explicit alternative to recovery. Distance is used
for erasures after authentication. No assumption is made about the values
sent by peers whose openings fail. Recovery determines the public input of
each escape, given the earlier ledger and the holder's own local inputs.
Ownership secrets and proof randomness are never published.
-/

namespace PanZk.Zkvm.SolanaSquared.Book

open PanZk.Zkvm.FocilInclusionList (weigh quorumStake totalStake)
open Dsig.Piop Dsig.Crypto.TensorZoda

set_option autoImplicit false

namespace CodedRows

variable {m n k cols : Nat}

/-- Widths of the intersections. A positive width assigns the *whole* row. -/
structure Partition (c : Committee m) (n : Nat) where
  width : Nat → Fin m → Nat
  capacity : ∀ i ∈ List.range n, totalStake (width i) ≤ totalStake c.stake
  quota : ∀ v, ((List.range n).map fun i => width i v).sum = n * c.stake v

open Classical in
noncomputable def present (p : Nat → Fin m → Nat) (S : Fin m → Bool) (i : Nat) : Bool :=
  decide (∃ v, S v = true ∧ 0 < p i v)

private theorem split_widths (a b : Fin m → Nat) (S : Fin m → Bool) :
    ∀ l, weigh (fun v => a v + b v) S l = weigh a S l + weigh b S l
  | [] => rfl
  | v :: l => by
    simp only [weigh, split_widths a b S l]
    cases S v <;> simp <;> omega

private theorem bounded (p : Nat → Fin m → Nat) (S : Fin m → Bool) (W : Nat) :
    ∀ l : List Nat, (∀ i ∈ l, totalStake (p i) ≤ W) →
      quorumStake (fun v => (l.map fun i => p i v).sum) S ≤ (l.filter (present p S)).length * W
  | [], _ => by
    have z : ∀ vs : List (Fin m), weigh (fun _ => 0) S vs = 0 := by
      intro vs
      induction vs <;> simp_all [weigh]
    simp [quorumStake, z]
  | i :: l, cap => by
    have ih := bounded p S W l (fun j hj => cap j (by simp [hj]))
    simp only [List.map_cons, List.sum_cons, quorumStake, split_widths, List.filter_cons]
    unfold quorumStake at ih
    by_cases h : present p S i = true
    · have hi := Nat.le_trans (weigh_mono (p i) (S := S) (W := fun _ => true)
        (fun _ _ => rfl) (List.finRange m)) (cap i (by simp))
      rw [ite_eq_left h, List.length_cons, Nat.succ_mul]
      omega
    · have z : ∀ vs : List (Fin m), weigh (p i) S vs = 0 := by
        intro vs
        induction vs with
        | nil => rfl
        | cons v vs hv =>
          simp only [weigh, hv]
          by_cases hs : S v = true
          · have hz : ¬ 0 < p i v := fun hp => h (decide_eq_true ⟨v, hs, hp⟩)
            rw [ite_eq_left hs]; omega
          · rw [ite_eq_right hs]
      rw [ite_eq_right h, z, Nat.zero_add]
      exact ih

private theorem scale (stake : Fin m → Nat) (S : Fin m → Bool) (n : Nat) :
    ∀ l, weigh (fun v => n * stake v) S l = n * weigh stake S l
  | [] => by simp [weigh]
  | v :: l => by
    simp only [weigh, scale stake S n l, Nat.mul_add]
    cases S v <;> simp

/-- More than one third of stake covers strictly more than k distinct rows. -/
theorem stakeWeightedPartition_covers_k_rows {c : Committee m} (p : Partition c n)
    (rate : 3 * k < n) {S : Fin m → Bool} (survive : totalStake c.stake < 3 * quorumStake c.stake S) :
    k < ((List.range n).filter (present p.width S)).length := by
  have cap := bounded p.width S _ _ p.capacity
  rw [show (fun v => ((List.range n).map fun i => p.width i v).sum) = (fun v => n * c.stake v)
      from funext p.quota, quorumStake, scale] at cap
  apply Nat.lt_of_mul_lt_mul_right (a := totalStake c.stake)
  calc
    k * totalStake c.stake ≤ k * (3 * quorumStake c.stake S) := Nat.mul_le_mul_left _ (Nat.le_of_lt survive)
    _ = 3 * k * quorumStake c.stake S := by rw [← Nat.mul_assoc, Nat.mul_comm k 3]
    _ < n * quorumStake c.stake S := Nat.mul_lt_mul_of_pos_right rate (by omega)
    _ ≤ _ := cap

variable {R : Type} [LawfulCommRing R] [DecidableEq R]

/-- The public message, column by column, and its coded X rows. -/
structure Matrix (G : LinearCode R n k (n - k + 1)) (cols : Nat) where
  col : Fin cols → List R
  size : ∀ j, (col j).length = k
  row : Nat → Fin cols → R
  coded : ∀ j, G.encode (col j) = (List.range n).map (fun i => row i j)

omit [LawfulCommRing R] in
private theorem erasures (a b : Nat → R) (ok : Nat → Bool) :
    ∀ l : List Nat, (∀ i ∈ l, ok i = true → a i = b i) →
      vecDist (l.map a) (l.map b) + (l.filter ok).length ≤ l.length
  | [], _ => Nat.le_refl 0
  | i :: l, agree => by
    have ih := erasures a b ok l (fun j hj => agree j (by simp [hj]))
    simp only [List.map_cons, vecDist, List.filter_cons, List.length_cons]
    by_cases h : ok i = true
    · rw [ite_eq_left h, List.length_cons, ite_eq_left (agree i (by simp) h)]
      omega
    · rw [ite_eq_right h]; split <;> omega

variable {G : LinearCode R n k (n - k + 1)}

/-- Even a candidate with no commitment of its own is determined by the surviving rows. -/
theorem any_k (x y : Matrix G cols) (ok : Nat → Bool)
    (many : k ≤ ((List.range n).filter ok).length)
    (agree : ∀ i ∈ List.range n, ok i = true → x.row i = y.row i) : x.col = y.col := by
  funext j
  apply unique_decodability_ball G (G.encode (x.col j)) _ _ (G.len_ok _ (x.size j)) (x.size j) (y.size j)
  have e := erasures (fun i => x.row i j) (fun i => y.row i j) ok (List.range n)
    (fun i hi h => congrFun (agree i hi h) j)
  have z : ∀ l : List R, vecDist l l = 0 := by
    intro l
    induction l <;> simp_all [vecDist]
  rw [z, x.coded, y.coded]
  rw [List.length_range] at e
  omega

abbrev Hash48 := Fin 48 → UInt8

/-- The three addressed Merkle roots and the digest of their concatenation.
The X opening receives the claimed leaf address and all of its siblings. -/
structure Commitment (G : LinearCode R n k (n - k + 1)) (cols : Nat) where
  treeX : List (Fin cols → R) → Hash48
  yz : (Fin cols → List R) → Hash48 × Hash48
  hash : Hash48 → Hash48 × Hash48 → Dg
  openX : Nat → (Fin cols → R) → List Hash48 → Hash48

def rootOf (z : Commitment G cols) (x : Matrix G cols) :=
  z.hash (z.treeX ((List.range n).map x.row)) (z.yz x.col)

def Commitment.checks (z : Commitment G cols) (d : Dg) (i : Nat) (row : Fin cols → R) (path : List Hash48) : Prop :=
  2 ^ path.length = n ∧ ∃ yz, z.hash (z.openX i row path) yz = d

variable {c : Committee m}

/-- A located disagreement, involving an actual stored path and the
particular settlement signed by the committee. -/
def BadOpening (H : Comp) (Q : Asked) (inst : Dg) (s : Settled) (z : Commitment G cols)
    (disk : Fin m → Nat → (Fin cols → R) → List Hash48 → Prop) : Prop :=
  ∃ (x : Matrix G cols) (nonce : Word) (v : Fin m) (i : Nat) (row : Fin cols → R) (path : List Hash48),
    WordIn H Q inst s (rootOf z x) nonce ∧ Says H Q s.committee nonce.toNat (settleWord H inst s (rootOf z x) nonce) ∧
    i ∈ List.range n ∧ disk v i row path ∧ z.checks (rootOf z x) i row path ∧ row ≠ x.row i

def stored (z : Commitment G cols) (p : Partition c n)
    (disk : Fin m → Nat → (Fin cols → R) → List Hash48 → Prop) (v : Fin m) (x : Matrix G cols) : Prop :=
  ∀ i ∈ List.range n, 0 < p.width i v → ∃ path, disk v i (x.row i) path ∧ z.checks (rootOf z x) i (x.row i) path

open Classical in
/-- Signed settlement → durable authenticated stripes → unique public bytes
and hence identical escape material for each holder. The body in Keeps is
what the seat ran. Only its assigned openings need remain on disk. -/
theorem honest_stake_stripes_reconstruct_escape {H : Comp} {Q : Asked} (nb : ¬ Broken H Q)
    (z : Commitment G cols) (p : Partition c n) (rate : 3 * k < n)
    (disk : Fin m → Nat → (Fin cols → R) → List Hash48 → Prop)
    (unpack : (Fin cols → List R) → List UInt8) (replay : Dg → List UInt8 → Option Dg)
    {t : Word} (enough : 2 * totalStake c.stake < 3 * t.toNat) (hq : QuorumIn H Q t c.places)
    {bad : Fin m → Bool} (few : 3 * quorumStake c.stake bad < totalStake c.stake) {inst : Dg}
    (keeps : ∀ v, bad v = false → Keeps H Q c (rootOf z) (fun pre x => replay pre (unpack x.col)) (stored z p disk) inst v)
    {s : Settled} (key : s.committee = quorumKey H t c.places) (approved : Approved H Q inst s) :
    (∃ t' i, OddBlock H Q t' i) ∨ BadOpening H Q inst s z disk ∨
    ∃ (x : Matrix G cols) (nonce : Word) (ok : Nat → Bool), WordIn H Q inst s (rootOf z x) nonce ∧
      Says H Q s.committee nonce.toNat (settleWord H inst s (rootOf z x) nonce) ∧
      replay s.pre (unpack x.col) = some s.post ∧ k < ((List.range n).filter ok).length ∧
      (∀ i ∈ List.range n, ok i = true → ∃ v path, bad v = false ∧ disk v i (x.row i) path ∧ z.checks (rootOf z x) i (x.row i) path) ∧
      (∀ y : Matrix G cols, (∀ i ∈ List.range n, ok i = true → y.row i = x.row i) →
        unpack y.col = unpack x.col ∧ ∀ (Item Witness : Type) (openFor : List UInt8 → Item → Witness) (a : Item),
          openFor (unpack y.col) a = openFor (unpack x.col) a) := by
  rcases settled_data_is_held nb c enough hq few keeps key approved with odd | ⟨d, nonce, word, says, held⟩
  · exact .inl odd
  refine .inr ?_
  by_cases fault : BadOpening H Q inst s z disk
  · exact .inl fault
  obtain ⟨_, _, x, _, rfl, run⟩ := somebody_honest_has_it held
  have many := stakeWeightedPartition_covers_k_rows p rate held
  refine .inr ⟨x, nonce, _, word, says, run, many, ?_, ?_⟩
  · intro i hi ho
    simp only [present, decide_eq_true_eq] at ho
    obtain ⟨v, hv, wi⟩ := ho
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hv
    obtain ⟨good, y, saved, root, _⟩ := hv
    obtain ⟨path, has, auth⟩ := saved i hi wi
    rw [root] at auth
    have eq : y.row i = x.row i := by
      exact Classical.byContradiction fun ne =>
        fault ⟨x, nonce, v, i, y.row i, path, word, says, hi, has, auth, ne⟩
    rw [eq] at auth has
    exact ⟨v, path, good, has, auth⟩
  · intro y agree
    rw [any_k y x _ (Nat.le_of_lt many) agree]
    exact ⟨rfl, fun _ _ _ _ => rfl⟩

/-- Run the same public replay on any completion. The root comparison
then gives a real, checkable page for every settled account, including
the holding accounts of notes, escrows and ledgers below. -/
theorem recovered_account_has_page {H : Comp} {Q : Asked} (nb : ¬ Broken H Q)
    (x y : Matrix G cols) (ok : Nat → Bool) (many : k ≤ ((List.range n).filter ok).length)
    (agree : ∀ i ∈ List.range n, ok i = true → x.row i = y.row i)
    (run : (Fin cols → List R) → L2State) {v : Vault} {s : L2State} (u : Under H Q v s)
    (good : GoodLedger (run x.col).accounts) (within : LedgerIn H Q (run x.col).accounts)
    (asked : RootIn H Q (run x.col)) (root : PanZk.Zkvm.SolanaSquared.Book.rootOf H (run x.col) = v.root)
    {e : Key × Account} (mine : e ∈ s.accounts) :
    ∃ a ∈ (run y.col).accounts, ∃ page : Page,
      page.record = enc a.1 a.2 ∧ page.record = enc e.1 e.2 ∧ page.Shows H Q v.root := by
  rw [← any_k x y ok many agree]
  exact follower_shows_a_page nb u good within asked root mine

#assert_std_axioms stakeWeightedPartition_covers_k_rows any_k honest_stake_stripes_reconstruct_escape recovered_account_has_page

end CodedRows
end PanZk.Zkvm.SolanaSquared.Book

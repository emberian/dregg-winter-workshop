import PanZk.Zkvm.ForestRound
import Dsig.Sheetpan.ForestSound

/-!
# The rounds over the table index of a forest opening of `2^k` tables

`dsig_binfield::pcs::forest` opens `N = 2^k` committed tables `p_0 .. p_(N-1)`
with weights `w_0 .. w_(N-1)` (here `gamma^i W_i`) by one opening. Before the
opening's own sum-check, `k` rounds bind the table index, low bit first.
Round `j` holds `2^(k-j)` tables; it pairs the tables `(2a, 2a + 1)`, the prover
sends `c0 = sum_a <p_2a, w_2a>` and `c2 = sum_a <p_2a + p_(2a+1), w_2a + w_(2a+1)>`
(`pair_terms`), the verifier draws `r_j` and moves the claim to
`sent claim c0 c2 r_j` (`sumcheck_challenge`), and each pair becomes the table
`p_2a + r_j (p_2a + p_(2a+1))` with its weight bound the same way (`bind_pair`).

Tables are functions `Nat → ι → E` read on the indices below `2^m`;
`idx : List ι` lists the coefficient indices of one table.

* `level_bound`, `level_complete`: one round over `2^(m+1)` tables. They are
  `ForestRound.round_bound` and `ForestRound.round_complete` over the index
  list `flat (2^m) idx` of all coefficients of all pairs; `m = 0` is that case.
* `exc`, `exc_bound`: the coins of one round that carry a false claim to a true
  one, as a predicate of the state and the message only (fixed before the coin),
  and the bound of two on every duplicate-free list of coins.
* `rounds_sound`: `k` rounds. If the first claim is not the total of the `2^k`
  tables and no round's coin is in that round's `exc`, the last claim is not
  `pair` of the one remaining table with the one remaining weight.
  `rounds_complete`: the messages of the tables themselves keep a true claim
  true. `rounds_count`: over all `|S|^k` coin tapes, against messages chosen
  from the coins drawn so far, at most `2 k |S|^(k-1)` tapes end at a true claim
  from a false one.
* `remaining`: after binding `r_0 .. r_(k-1)` the remaining table is
  `sum_(i<2^k) e_i p_i`, `e_i = prod_(j<k) (if bit j of i then r_j else 1 + r_j)`
  (`coef`, the `index_weights` of the Rust and `ForestSound.weight`).
* `batch_bound`, `batch_claims`: the coin `gamma` that batches the tables.
  If some `<p_i, W_i> ≠ sigma_i`, at most `N - 1` coins of any duplicate-free
  list give `sum_i gamma^i <p_i, W_i> = sum_i gamma^i sigma_i`.
* `head_claim_rounds`, `head_weights_coef`, `head_check_remaining`: on a table
  satisfying the circuit's `Forest.head`, `ForestSound.head_claim`,
  `head_weights` and `head_check` restated with `claims`, `coef` and `after`.

The Rust computes `sent` in `sumcheck_challenge`, the message in `pair_terms`,
`bind` in `bind_pair` and `coef` in `index_weights`; that correspondence is
read, not proved. The proximity of the combined stage-0 word is a separate
obligation, stated in the module documentation of the Rust.
-/
namespace PanZk.Zkvm.ForestIndex
open Dsig.Piop Dsig.Category Dsig.BinField
open PanZk.Zkvm.BinExtVole PanZk.Zkvm.LineFold PanZk.Zkvm.ForestRound
open Dsig.Sheetpan.ForestSound (sumTo prodTo sumTo_congr prodTo_congr sumTo_succ_left
  sumTo_mul_left sentAll rounds_chain)

set_option autoImplicit false
variable {ι : Type}

/-! ## Sums -/

theorem sumTo_add (f g : Nat → E) : ∀ n, sumTo (fun a => f a + g a) n = sumTo f n + sumTo g n
  | 0 => by simp only [sumTo]; grind
  | n + 1 => by simp only [sumTo]; rw [sumTo_add f g n]; grind

theorem sumTo_sub (f g : Nat → E) : ∀ n, sumTo (fun a => f a - g a) n = sumTo f n - sumTo g n
  | 0 => by simp only [sumTo]; grind
  | n + 1 => by simp only [sumTo]; rw [sumTo_sub f g n]; grind

theorem sumTo_append (f : Nat → E) (n : Nat) :
    ∀ n', sumTo f (n + n') = sumTo f n + sumTo (fun b => f (n + b)) n'
  | 0 => by simp only [sumTo, Nat.add_zero]; grind
  | n' + 1 => by
    rw [← Nat.add_assoc]; simp only [sumTo]; rw [sumTo_append f n n']; grind

theorem sumTo_pairs (f : Nat → E) :
    ∀ n, sumTo f (2 * n) = sumTo (fun a => f (2 * a) + f (2 * a + 1)) n
  | 0 => rfl
  | n + 1 => by
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by omega]
    simp only [sumTo]; rw [sumTo_pairs f n]; grind

/-! ## One round over `2^(m+1)` tables -/

/-- The coefficient indices of `n` tables: `(a, i)` is coefficient `i` of table `a`. -/
def flat (n : Nat) (idx : List ι) : List (Nat × ι) :=
  (List.range n).flatMap fun a => idx.map fun i => (a, i)

theorem pair_append {κ : Type} (p w : κ → E) :
    ∀ l1 l2 : List κ, pair p w (l1 ++ l2) = pair p w l1 + pair p w l2
  | [], l2 => by simp only [List.nil_append, pair]; grind
  | i :: l1, l2 => by simp only [List.cons_append, pair]; rw [pair_append p w l1 l2]; grind

theorem pair_row (P W : Nat → ι → E) (a : Nat) : ∀ idx : List ι,
    pair (fun x : Nat × ι => P x.1 x.2) (fun x => W x.1 x.2) (idx.map fun i => (a, i)) =
      pair (P a) (W a) idx
  | [] => rfl
  | i :: idx => by simp only [List.map_cons, pair]; rw [pair_row P W a idx]

theorem pair_flat (P W : Nat → ι → E) (idx : List ι) : ∀ n,
    pair (fun x : Nat × ι => P x.1 x.2) (fun x => W x.1 x.2) (flat n idx) =
      sumTo (fun a => pair (P a) (W a) idx) n
  | 0 => rfl
  | n + 1 => by
    have e : flat (n + 1) idx = flat n idx ++ idx.map fun i => (n, i) := by
      simp only [flat, List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
        List.append_nil]
    rw [e, pair_append, pair_flat P W idx n, pair_row]
    rfl

/-- The total of `2^m` tables against their weights. -/
def total (m : Nat) (p w : Nat → ι → E) (idx : List ι) : E :=
  sumTo (fun a => pair (p a) (w a) idx) (2 ^ m)

/-- The tables after a round at the coin `t`: pair `(2a, 2a + 1)` becomes
    `p_2a + t (p_2a + p_(2a+1))` (`bind_pair`). -/
def bind (p : Nat → ι → E) (t : E) : Nat → ι → E :=
  fun a => line (p (2 * a)) (p (2 * a + 1)) t

/-- `c0 = sum_a <p_2a, w_2a>` of a round over `2^(m+1)` tables (`pair_terms`). -/
def msg0 (m : Nat) (p w : Nat → ι → E) (idx : List ι) : E :=
  total m (fun a => p (2 * a)) (fun a => w (2 * a)) idx

/-- `c2 = sum_a <p_2a + p_(2a+1), w_2a + w_(2a+1)>` of a round over `2^(m+1)` tables. -/
def msg2 (m : Nat) (p w : Nat → ι → E) (idx : List ι) : E :=
  total m (fun a i => p (2 * a) i + p (2 * a + 1) i) (fun a i => w (2 * a) i + w (2 * a + 1) i) idx

theorem total_succ (m : Nat) (p w : Nat → ι → E) (idx : List ι) :
    total (m + 1) p w idx =
      pair (fun x : Nat × ι => p (2 * x.1) x.2) (fun x => w (2 * x.1) x.2) (flat (2 ^ m) idx) +
      pair (fun x : Nat × ι => p (2 * x.1 + 1) x.2) (fun x => w (2 * x.1 + 1) x.2)
        (flat (2 ^ m) idx) := by
  rw [pair_flat (fun a => p (2 * a)) (fun a => w (2 * a)),
    pair_flat (fun a => p (2 * a + 1)) (fun a => w (2 * a + 1)), ← sumTo_add, total,
    show 2 ^ (m + 1) = 2 * 2 ^ m by rw [Nat.pow_succ, Nat.mul_comm], sumTo_pairs]

theorem total_bind (m : Nat) (p w : Nat → ι → E) (idx : List ι) (t : E) :
    total m (bind p t) (bind w t) idx =
      pair (line (fun x : Nat × ι => p (2 * x.1) x.2) (fun x => p (2 * x.1 + 1) x.2) t)
        (line (fun x : Nat × ι => w (2 * x.1) x.2) (fun x => w (2 * x.1 + 1) x.2) t)
        (flat (2 ^ m) idx) :=
  (pair_flat (bind p t) (bind w t) idx (2 ^ m)).symm

theorem total_zero (p w : Nat → ι → E) (idx : List ι) : total 0 p w idx = pair (p 0) (w 0) idx := by
  simp only [total, Nat.pow_zero, sumTo]; grind

/-- A round over `2^(m+1)` tables on a false claim: whatever message is sent,
    at most two coins of any duplicate-free list leave the next claim true. -/
theorem level_bound (m : Nat) (idx : List ι) (p w : Nat → ι → E) (claim c0 c2 : E)
    (bad : total (m + 1) p w idx ≠ claim) (S : List E) (nd : S.Nodup) :
    (S.filter fun t => decide
      (sent claim c0 c2 t = total m (bind p t) (bind w t) idx)).length ≤ 2 := by
  have h := round_bound (flat (2 ^ m) idx) (fun x => p (2 * x.1) x.2) (fun x => p (2 * x.1 + 1) x.2)
    (fun x => w (2 * x.1) x.2) (fun x => w (2 * x.1 + 1) x.2) claim c0 c2
    (by rwa [← total_succ]) S nd
  simpa only [total_bind] using h

/-- The message of the tables themselves keeps a true claim true at every coin. -/
theorem level_complete (m : Nat) (idx : List ι) (p w : Nat → ι → E) (t : E) :
    sent (total (m + 1) p w idx) (msg0 m p w idx) (msg2 m p w idx) t =
      total m (bind p t) (bind w t) idx := by
  have e0 : msg0 m p w idx =
      pair (fun x : Nat × ι => p (2 * x.1) x.2) (fun x => w (2 * x.1) x.2) (flat (2 ^ m) idx) :=
    (pair_flat (fun a => p (2 * a)) (fun a => w (2 * a)) idx (2 ^ m)).symm
  have e2 : msg2 m p w idx =
      pair (fun x : Nat × ι => p (2 * x.1) x.2 + p (2 * x.1 + 1) x.2)
        (fun x => w (2 * x.1) x.2 + w (2 * x.1 + 1) x.2) (flat (2 ^ m) idx) :=
    (pair_flat (fun a i => p (2 * a) i + p (2 * a + 1) i)
      (fun a i => w (2 * a) i + w (2 * a + 1) i) idx (2 ^ m)).symm
  rw [total_succ, total_bind, e0, e2]
  exact round_complete _ _ _ _ _ t

/-- The coins at which a round over `2^(m+1)` tables in the state `(p, w, claim)`
    with message `(c0, c2)` carries a false claim to a true one. It reads only
    the state and the message, so it is fixed before the round's coin is drawn;
    it is empty when the claim is true. -/
def exc (m : Nat) (idx : List ι) (p w : Nat → ι → E) (claim c0 c2 : E) (t : E) : Bool :=
  decide (total (m + 1) p w idx ≠ claim) &&
    decide (sent claim c0 c2 t = total m (bind p t) (bind w t) idx)

theorem exc_bound (m : Nat) (idx : List ι) (p w : Nat → ι → E) (claim c0 c2 : E)
    (S : List E) (nd : S.Nodup) : (S.filter (exc m idx p w claim c0 c2)).length ≤ 2 := by
  by_cases bad : total (m + 1) p w idx = claim
  · rw [List.filter_eq_nil_iff.mpr fun t _ => by simp [exc, bad]]
    exact Nat.zero_le _
  · rw [List.filter_congr (q := fun t => decide
        (sent claim c0 c2 t = total m (bind p t) (bind w t) idx))
      fun t _ => by simp only [exc, ne_eq, bad, not_false_eq_true, decide_true, Bool.true_and]]
    exact level_bound m idx p w claim c0 c2 bad S nd

/-! ## `k` rounds -/

/-- The tables after binding the coins `r 0, .., r (j - 1)`, in that order:
    round `j` binds bit `j` of the original index. -/
def after (p : Nat → ι → E) (r : Nat → E) : Nat → Nat → ι → E
  | 0 => p
  | j + 1 => bind (after p r j) (r j)

/-- The claim after `j` rounds with the messages `(c0 i, c2 i)` and coins `r i`. -/
def claims (claim : E) (c0 c2 r : Nat → E) : Nat → E
  | 0 => claim
  | j + 1 => sent (claims claim c0 c2 r j) (c0 j) (c2 j) (r j)

/-- `k` index rounds over `2^k` tables. Round `j < k` holds `2^(k-j)` tables;
    its exceptional set is `exc (k - 1 - j)` of the state it reached and its
    message. If the first claim is not the total and each coin `r j` is outside
    its round's exceptional set, the last claim is not `pair` of the remaining
    table with the remaining weight.

    Who discharges `fresh`: the verifier draws `r j` after the message
    `(c0 j, c2 j)`, and the state of round `j` is a function of the earlier
    coins and messages, so `exc` of round `j` is fixed before `r j`; by
    `exc_bound` it holds at most two coins of the coin space. `rounds_count`
    counts the tapes over all rounds against messages chosen adaptively. -/
theorem rounds_sound (k : Nat) (idx : List ι) (p w : Nat → ι → E) (claim : E) (c0 c2 r : Nat → E)
    (bad : total k p w idx ≠ claim)
    (fresh : ∀ j, j < k → exc (k - 1 - j) idx (after p r j) (after w r j)
      (claims claim c0 c2 r j) (c0 j) (c2 j) (r j) = false) :
    claims claim c0 c2 r k ≠ pair (after p r k 0) (after w r k 0) idx := by
  have inv : ∀ j, j ≤ k → total (k - j) (after p r j) (after w r j) idx ≠ claims claim c0 c2 r j := by
    intro j
    induction j with
    | zero => intro _; simpa [after, claims] using bad
    | succ j ih =>
      intro hj
      have prev := ih (by omega)
      have hf := fresh j (by omega)
      rw [show k - j = k - 1 - j + 1 by omega] at prev
      simp only [exc, prev, ne_eq, not_false_eq_true, decide_true, Bool.true_and,
        decide_eq_false_iff_not] at hf
      rw [show k - (j + 1) = k - 1 - j by omega]
      simp only [after, claims]
      exact fun e => hf e.symm
  have h := inv k (Nat.le_refl k)
  rw [Nat.sub_self, total_zero] at h
  exact fun e => h e.symm

/-- `k` rounds with the messages of the tables themselves: a true first claim
    ends at `pair` of the remaining table with the remaining weight, at every coin. -/
theorem rounds_complete (k : Nat) (idx : List ι) (p w : Nat → ι → E) (r : Nat → E) :
    claims (total k p w idx) (fun j => msg0 (k - 1 - j) (after p r j) (after w r j) idx)
      (fun j => msg2 (k - 1 - j) (after p r j) (after w r j) idx) r k =
      pair (after p r k 0) (after w r k 0) idx := by
  have inv : ∀ j, j ≤ k → claims (total k p w idx)
      (fun j => msg0 (k - 1 - j) (after p r j) (after w r j) idx)
      (fun j => msg2 (k - 1 - j) (after p r j) (after w r j) idx) r j =
      total (k - j) (after p r j) (after w r j) idx := by
    intro j
    induction j with
    | zero => intro _; rfl
    | succ j ih =>
      intro hj
      simp only [claims]
      rw [ih (by omega), show k - j = k - 1 - j + 1 by omega, level_complete,
        show k - (j + 1) = k - 1 - j by omega]
      rfl
  rw [inv k (Nat.le_refl k), Nat.sub_self, total_zero]

theorem after_congr (p : Nat → ι → E) {r r' : Nat → E} :
    ∀ j, (∀ i, i < j → r i = r' i) → after p r j = after p r' j
  | 0, _ => rfl
  | j + 1, h => by
    simp only [after]; rw [after_congr p j (fun i hi => h i (by omega)), h j (by omega)]

theorem claims_congr (claim : E) {c0 c2 r c0' c2' r' : Nat → E} :
    ∀ j, (∀ i, i < j → c0 i = c0' i ∧ c2 i = c2' i ∧ r i = r' i) →
      claims claim c0 c2 r j = claims claim c0' c2' r' j
  | 0, _ => rfl
  | j + 1, h => by
    obtain ⟨a, b, c⟩ := h j (by omega)
    simp only [claims]; rw [claims_congr claim j (fun i hi => h i (by omega)), a, b, c]

/-- Coin `j` of a tape. -/
def coinAt (rs : List E) (j : Nat) : E := rs.getD j 0

/-- The message of round `j` when the prover answers the coins drawn so far with `play`. -/
def msgAt (play : List E → E × E) (rs : List E) (j : Nat) : E × E := play (rs.take j)

/-- After the coins `rs`, the claim equals the total of the remaining `2^(k - |rs|)` tables. -/
def holdsAfter (k : Nat) (idx : List ι) (p w : Nat → ι → E) (claim : E)
    (play : List E → E × E) (rs : List E) : Bool :=
  decide (claims claim (fun j => (msgAt play rs j).1) (fun j => (msgAt play rs j).2) (coinAt rs)
      rs.length =
    total (k - rs.length) (after p (coinAt rs) rs.length) (after w (coinAt rs) rs.length) idx)

theorem length_of_mem_tuples (S : List E) :
    ∀ n (rs : List E), rs ∈ Twist.tuples S n → rs.length = n
  | 0, rs, h => by simp only [Twist.tuples, List.mem_singleton] at h; simp [h]
  | n + 1, rs, h => by
    simp only [Twist.tuples, List.mem_flatMap, List.mem_map] at h
    obtain ⟨_, _, rs', hrs', rfl⟩ := h
    simp [length_of_mem_tuples S n rs' hrs']

/-- `k` rounds against messages chosen from the coins drawn so far (`play`
    answers the coins of the earlier rounds with the message of the next): of
    the `|S|^k` coin tapes over a duplicate-free `S`, at most `2 k |S|^(k-1)`
    carry a false first claim to a last claim equal to `pair` of the remaining
    table with the remaining weight. With `S` the whole field and the coins
    uniform, the fraction is at most `2 k / |S|`. -/
theorem rounds_count (S : List E) (nd : S.Nodup) (k : Nat) (idx : List ι) (p w : Nat → ι → E)
    (claim : E) (play : List E → E × E) (bad : total k p w idx ≠ claim) :
    ((Twist.tuples S k).filter fun rs => decide
      (claims claim (fun j => (msgAt play rs j).1) (fun j => (msgAt play rs j).2) (coinAt rs) k =
        pair (after p (coinAt rs) k 0) (after w (coinAt rs) k 0) idx)).length * S.length ≤
      2 * k * S.length ^ k := by
  let live := holdsAfter k idx p w claim play
  have hflip : ∀ pref : List E, pref.length < k → live pref = false →
      (S.filter (fun t => live (pref ++ [t]))).length ≤ 2 := by
    intro pref hlen hdead
    have coin_old : ∀ t i, i < pref.length → coinAt (pref ++ [t]) i = coinAt pref i := by
      intro t i hi
      simp [coinAt, List.getD_eq_getElem?_getD, List.getElem?_append_left hi]
    have coin_new : ∀ t, coinAt (pref ++ [t]) pref.length = t := by
      intro t; simp [coinAt, List.getD_eq_getElem?_getD]
    have msg_old : ∀ t i, i ≤ pref.length → msgAt play (pref ++ [t]) i = msgAt play pref i := by
      intro t i hi
      simp only [msgAt, List.take_append_of_le_length hi]
    let A := after p (coinAt pref) pref.length
    let B := after w (coinAt pref) pref.length
    let C := claims claim (fun j => (msgAt play pref j).1) (fun j => (msgAt play pref j).2)
      (coinAt pref) pref.length
    let M := msgAt play pref pref.length
    have key : ∀ t, live (pref ++ [t]) =
        decide (sent C M.1 M.2 t = total (k - 1 - pref.length) (bind A t) (bind B t) idx) := by
      intro t
      have ha : ∀ q : Nat → ι → E, after q (coinAt (pref ++ [t])) (pref.length + 1) =
          bind (after q (coinAt pref) pref.length) t := by
        intro q
        simp only [after]
        rw [after_congr q pref.length (fun i hi => coin_old t i hi), coin_new]
      have hc : claims claim (fun j => (msgAt play (pref ++ [t]) j).1)
          (fun j => (msgAt play (pref ++ [t]) j).2) (coinAt (pref ++ [t])) (pref.length + 1) =
          sent C M.1 M.2 t := by
        simp only [claims]
        rw [claims_congr claim pref.length (fun i hi =>
          ⟨by rw [msg_old t i (by omega)], by rw [msg_old t i (by omega)], coin_old t i hi⟩),
          msg_old t pref.length (Nat.le_refl _), coin_new]
      simp only [live, holdsAfter, List.length_append, List.length_singleton]
      rw [hc, ha p, ha w, show k - (pref.length + 1) = k - 1 - pref.length by omega]
    rw [List.filter_congr (fun t _ => key t)]
    refine level_bound (k - 1 - pref.length) idx A B C M.1 M.2 ?_ S nd
    rw [show k - 1 - pref.length + 1 = k - pref.length by omega]
    intro e
    have : live pref = true := by
      simp only [live, holdsAfter]; exact decide_eq_true e.symm
    rw [hdead] at this
    exact Bool.false_ne_true this
  have init : live [] = false := by
    simp only [live, holdsAfter, List.length_nil, Nat.sub_zero]
    exact decide_eq_false fun e => bad e.symm
  have b := Twist.rbr_count S live (fun _ => 2) k hflip k [] (by simp) init
  rw [Twist.countLive_eq_filter_length, List.length_nil, Twist.degSum_const (fun _ => 2) 2 k 0 (fun _ _ => rfl)] at b
  simp only [List.nil_append] at b
  have e : ((Twist.tuples S k).filter fun rs => decide
      (claims claim (fun j => (msgAt play rs j).1) (fun j => (msgAt play rs j).2) (coinAt rs) k =
        pair (after p (coinAt rs) k 0) (after w (coinAt rs) k 0) idx)) =
      (Twist.tuples S k).filter live := by
    apply List.filter_congr
    intro rs hrs
    have hl := length_of_mem_tuples S k rs hrs
    simp only [live, holdsAfter, hl, Nat.sub_self, total_zero]
  rw [e, Nat.mul_comm 2 k]
  exact b

/-! ## The remaining table is the index-weighted sum -/

/-- `e_i = prod_(j<k) (if bit j of i then r_j else 1 + r_j)`: bit `j` of the
    table index is bound by `r_j` (`index_weights`, `ForestSound.weight`). -/
def coef (r : Nat → E) (k i : Nat) : E :=
  prodTo (fun j => if i.testBit j then r j else 1 + r j) k

theorem coef_low (r : Nat → E) (j b : Nat) (hb : b < 2 ^ j) :
    coef r (j + 1) b = coef r j b * (1 + r j) := by
  simp only [coef, prodTo, Nat.testBit_lt_two_pow hb, Bool.false_eq_true, ↓reduceIte]

theorem coef_high (r : Nat → E) (j b : Nat) (hb : b < 2 ^ j) :
    coef r (j + 1) (2 ^ j + b) = coef r j b * r j := by
  simp only [coef, prodTo, Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow hb, Bool.not_false,
    ↓reduceIte]
  congr 1
  exact prodTo_congr fun t ht => by simp only [Nat.testBit_two_pow_add_gt ht]

/-- After `j` rounds, table `a` is `sum_(b<2^j) e_b p_(2^j a + b)`. -/
theorem after_sum (p : Nat → ι → E) (r : Nat → E) : ∀ j a x,
    after p r j a x = sumTo (fun b => coef r j b * p (2 ^ j * a + b) x) (2 ^ j)
  | 0, a, x => by
    simp only [after, Nat.pow_zero, Nat.one_mul, sumTo, coef, prodTo]; grind
  | j + 1, a, x => by
    have e0 := after_sum p r j (2 * a) x
    have e1 := after_sum p r j (2 * a + 1) x
    show lerp (after p r j (2 * a) x) (after p r j (2 * a + 1) x) (r j) = _
    have hN : 2 ^ (j + 1) = 2 ^ j + 2 ^ j := by rw [Nat.pow_succ]; omega
    have h0 : sumTo (fun b => coef r (j + 1) b * p (2 ^ (j + 1) * a + b) x) (2 ^ j) =
        (1 + r j) * sumTo (fun b => coef r j b * p (2 ^ j * (2 * a) + b) x) (2 ^ j) := by
      rw [sumTo_mul_left]
      refine sumTo_congr fun b hb => ?_
      rw [coef_low r j b hb, show 2 ^ (j + 1) * a = 2 ^ j * (2 * a) by
        rw [Nat.pow_succ, Nat.mul_assoc, Nat.mul_comm 2 a]]
      grind
    have h1 : sumTo (fun b => coef r (j + 1) (2 ^ j + b) * p (2 ^ (j + 1) * a + (2 ^ j + b)) x)
        (2 ^ j) = r j * sumTo (fun b => coef r j b * p (2 ^ j * (2 * a + 1) + b) x) (2 ^ j) := by
      rw [sumTo_mul_left]
      refine sumTo_congr fun b hb => ?_
      rw [coef_high r j b hb, show 2 ^ (j + 1) * a + (2 ^ j + b) = 2 ^ j * (2 * a + 1) + b by
        rw [Nat.pow_succ, Nat.mul_assoc, Nat.mul_comm 2 a, Nat.mul_add, Nat.mul_one, Nat.add_assoc]]
      grind
    rw [e0, e1]
    conv => rhs; rw [hN]
    rw [sumTo_append, ← hN, h0, h1]
    simp only [lerp]
    grind

/-- After binding `r 0 .. r (k-1)`, low bit first, the one remaining table is
    `sum_(i<2^k) e_i p_i`. The weight tables are bound by the same rounds, so the
    remaining weight is `sum_(i<2^k) e_i w_i`: the same theorem at `w`. -/
theorem remaining (p : Nat → ι → E) (r : Nat → E) (k : Nat) :
    after p r k 0 = fun x => sumTo (fun i => coef r k i * p i x) (2 ^ k) :=
  funext fun x => by rw [after_sum]; simp only [Nat.mul_zero, Nat.zero_add]

/-! ## The batching coin -/

theorem evalCoeffs_range (g : E) : ∀ (d : Nat → E) (n : Nat),
    UniPoly.evalCoeffs ((List.range n).map d) g = sumTo (fun i => g ^ i * d i) n
  | _, 0 => rfl
  | d, n + 1 => by
    rw [List.range_succ_eq_map, List.map_cons, List.map_map, sumTo_succ_left]
    have ih := evalCoeffs_range g (fun i => d (i + 1)) n
    show d 0 + g * UniPoly.evalCoeffs ((List.range n).map fun i => d (i + 1)) g = _
    rw [ih, sumTo_mul_left]
    have : sumTo (fun t => g * (g ^ t * d (t + 1))) n = sumTo (fun t => g ^ (t + 1) * d (t + 1)) n :=
      sumTo_congr fun t _ => by rw [Lean.Grind.Semiring.pow_succ]; grind
    rw [this, Lean.Grind.Semiring.pow_zero]
    grind

/-- If some difference `d i` below `n` is not zero, at most `n - 1` coins of any
    duplicate-free list are roots of `sum_(i<n) g^i d_i`. -/
theorem batch_bound (n : Nat) (d : Nat → E) (nz : ∃ i, i < n ∧ d i ≠ 0)
    (S : List E) (nd : S.Nodup) :
    (S.filter fun g => decide (sumTo (fun i => g ^ i * d i) n = 0)).length ≤ n - 1 := by
  obtain ⟨i, hi, hd⟩ := nz
  have h := schwartzZippel_roots_le_deg (n - 1) ⟨(List.range n).map d⟩ S nd
    (by simp only [List.length_map, List.length_range]; omega)
    ⟨d i, List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩, hd⟩
  simp only [UniPoly.eval, evalCoeffs_range] at h
  exact h

/-- The batching of the tables by `gamma`: if some `x i ≠ s i` below `n` (some
    table's `<p_i, W_i>` is not its `sigma_i`), at most `n - 1` coins of any
    duplicate-free list give `sum_i gamma^i x_i = sum_i gamma^i s_i`. Who
    discharges the count: `gamma` is drawn after every `x_i` and `s_i` is fixed. -/
theorem batch_claims (n : Nat) (x s : Nat → E) (ne : ∃ i, i < n ∧ x i ≠ s i)
    (S : List E) (nd : S.Nodup) :
    (S.filter fun g => decide
      (sumTo (fun i => g ^ i * x i) n = sumTo (fun i => g ^ i * s i) n)).length ≤ n - 1 := by
  have h := batch_bound n (fun i => x i - s i)
    (by obtain ⟨i, hi, h⟩ := ne; exact ⟨i, hi, fun e => h (by grind)⟩) S nd
  refine Nat.le_trans (Twist.length_filter_mono S _ _ fun g _ hg => ?_) h
  have e := of_decide_eq_true hg
  apply decide_eq_true
  have hs : sumTo (fun i => g ^ i * (x i - s i)) n =
      sumTo (fun i => g ^ i * x i) n - sumTo (fun i => g ^ i * s i) n := by
    rw [← sumTo_sub]; exact sumTo_congr fun t _ => by grind
  rw [hs, e]; grind

/-! ## The batching coin and the index rounds together -/

/-- The batching coins that carry claims of which some is false to a true
    batched claim: `g` such that some `x i ≠ s i` below `n` and
    `sum_i g^i x_i = sum_i g^i s_i`. It reads only `x` and `s`, so it is fixed
    before `gamma` is drawn. -/
def batchExc (n : Nat) (x s : Nat → E) (g : E) : Bool :=
  (List.range n).any (fun i => decide (x i ≠ s i)) &&
    decide (sumTo (fun i => g ^ i * x i) n = sumTo (fun i => g ^ i * s i) n)

/-- At most `n - 1` coins of any duplicate-free list are exceptional for the
    batching (`batch_claims`; none when every claim holds). -/
theorem batchExc_bound (n : Nat) (x s : Nat → E) (S : List E) (nd : S.Nodup) :
    (S.filter (batchExc n x s)).length ≤ n - 1 := by
  by_cases ne : ∃ i, i < n ∧ x i ≠ s i
  · refine Nat.le_trans (Twist.length_filter_mono S _ _ fun g _ hg => ?_) (batch_claims n x s ne S nd)
    simp only [batchExc, Bool.and_eq_true] at hg
    exact hg.2
  · rw [List.filter_eq_nil_iff.mpr fun g _ hg => ne ?_]
    · exact Nat.zero_le _
    · simp only [batchExc, Bool.and_eq_true, List.any_eq_true, List.mem_range, decide_eq_true_eq] at hg
      exact hg.1

theorem pair_scale (p w : ι → E) (c : E) : ∀ idx : List ι, pair p (fun x => c * w x) idx = c * pair p w idx
  | [] => by simp only [pair]; grind
  | i :: idx => by simp only [pair]; rw [pair_scale p w c idx]; grind

/-- **The forest opening's claims from the one remaining claim.** Tables
    `p_i` with weights `W_i` and claims `s_i`, `i < 2^k`, batched by `g`
    (weights `g^i W_i`, first claim `sum_i g^i s_i`) and bound by the `k`
    index rounds with messages `(c0 j, c2 j)` and coins `r j`: if `g` is not
    exceptional for the batching (`batchExc`), no round's coin is in its
    round's `exc`, and the last claim is `pair` of the combined table
    `sum_i e_i p_i` with the combined weight `sum_i e_i g^i W_i`
    (`remaining`), then every table's claim holds: `<p_i, W_i> = s_i`.

    Who discharges the hypotheses: `hg` by `gamma` being drawn after the
    tables and claims are fixed (at most `2^k - 1` coins, `batchExc_bound`);
    `fresh` by each `r j` being drawn after the round's message (at most two
    coins each, `exc_bound`; over adaptive messages `rounds_count`); `last` is
    what an opening of the one combined table at the remaining claim
    establishes, together with each `p_i` being the table its root commits
    to (the proximity of the combined stage-0 word). -/
theorem forest_claims (k : Nat) (idx : List ι) (p W : Nat → ι → E) (s : Nat → E) (g : E) (c0 c2 r : Nat → E)
    (hg : batchExc (2 ^ k) (fun i => pair (p i) (W i) idx) s g = false)
    (fresh : ∀ j, j < k → exc (k - 1 - j) idx (after p r j) (after (fun i x => g ^ i * W i x) r j)
      (claims (sumTo (fun i => g ^ i * s i) (2 ^ k)) c0 c2 r j) (c0 j) (c2 j) (r j) = false)
    (last : claims (sumTo (fun i => g ^ i * s i) (2 ^ k)) c0 c2 r k =
      pair (fun x => sumTo (fun i => coef r k i * p i x) (2 ^ k))
        (fun x => sumTo (fun i => coef r k i * (g ^ i * W i x)) (2 ^ k)) idx) :
    ∀ i, i < 2 ^ k → pair (p i) (W i) idx = s i := by
  intro i hi
  refine Decidable.byContradiction fun hne => ?_
  have htot : total k p (fun i x => g ^ i * W i x) idx ≠ sumTo (fun i => g ^ i * s i) (2 ^ k) := by
    intro e
    have hsum : sumTo (fun i => g ^ i * pair (p i) (W i) idx) (2 ^ k) = sumTo (fun i => g ^ i * s i) (2 ^ k) := by
      rw [← e, total]; exact sumTo_congr fun a _ => (pair_scale (p a) (W a) (g ^ a) idx).symm
    have hb : batchExc (2 ^ k) (fun i => pair (p i) (W i) idx) s g = true := by
      simp only [batchExc, Bool.and_eq_true, List.any_eq_true, List.mem_range, decide_eq_true_eq]
      exact ⟨⟨i, hi, hne⟩, hsum⟩
    rw [hg] at hb
    exact Bool.false_ne_true hb
  have hr := rounds_sound k idx p (fun i x => g ^ i * W i x) _ c0 c2 r htot fresh
  rw [remaining p r k, remaining (fun i x => g ^ i * W i x) r k] at hr
  exact hr last

#assert_std_axioms level_bound level_complete exc_bound rounds_sound rounds_complete rounds_count
  remaining batch_bound batch_claims batchExc_bound pair_scale forest_claims

/-! ## The circuit's rows, in these terms

`Dsig.Sheetpan.ForestSound` states what the rows of `Forest.head` define, over
any decoding `d` of the table's words into a ring. Read in `E`, its claim is
`claims` of the messages and coins in the named cells, its weights are `coef`
of the coins, and its check is `M` times the remaining weight table of
`remaining` for the tables `gamma^i W_i`. -/

section rows
open Dsig.Sheetpan

theorem claims_sentAll (claim : E) (c0 c2 r : Nat → E) (n : Nat) :
    claims claim c0 c2 r n = sentAll claim ((List.range n).map fun j => (c0 j, c2 j, r j)) :=
  rounds_chain (claims claim c0 c2 r) c0 c2 r n (fun _ _ => rfl)

variable {d : Decode E} {sw : Seg} {ps : List Nat}

/-- On a table satisfying `head`, the cell `claimOut` holds the claim after the
    `k` rounds whose messages and coins are in the cells `c0_j`, `c2_j`, `r_j`,
    from `sum_i gamma^i sigma_i`. Hypotheses as for `ForestSound.head_claim`. -/
theorem head_claim_rounds (hd : d.Lawful) (seg : Nat → Seg) (hw : seg 0 = sw)
    (hk : 1 ≤ ForestSound.g ps 0) (h : (Forest.head.piece ps).Holds d seg) :
    ForestSound.X d sw (Forest.claimOut (ForestSound.g ps 0) (ForestSound.g ps 4)) =
      claims (sumTo (fun i => ForestSound.gam d sw ps ^ i * ForestSound.sig d sw ps i)
          (2 ^ ForestSound.g ps 0))
        (fun j => (ForestSound.round d sw ps j).1) (fun j => (ForestSound.round d sw ps j).2.1)
        (ForestSound.rv d sw ps) (ForestSound.g ps 0) := by
  rw [ForestSound.head_claim hd seg hw hk h, claims_sentAll]
  rfl

/-- On a table satisfying `head`, the cell `weightOut i` holds `coef` of the
    coins in the cells `r_j`. Hypotheses as for `ForestSound.head_weights`. -/
theorem head_weights_coef (hd : d.Lawful) (hone : d.ext 1 0 0 0 0 = 1) (seg : Nat → Seg)
    (hw : seg 0 = sw) (hk : 1 ≤ ForestSound.g ps 0) (h : (Forest.head.piece ps).Holds d seg) :
    ∀ i, i < 2 ^ ForestSound.g ps 0 →
      ForestSound.X d sw (Forest.weightOut (ForestSound.g ps 0) (ForestSound.g ps 4) i) =
        coef (ForestSound.rv d sw ps) (ForestSound.g ps 0) i :=
  ForestSound.head_weights hd hone seg hw hk h

/-- On a table satisfying `head`, `E = M * W*(.)` where `W*` is the weight left
    after binding the tables `gamma^i W_i` (here tables of one coefficient) with
    the coins in the cells `r_j`. Hypotheses as for `ForestSound.head_check`. -/
theorem head_check_remaining (hd : d.Lawful) (hone : d.ext 1 0 0 0 0 = 1) (seg : Nat → Seg)
    (hw : seg 0 = sw) (hk : 1 ≤ ForestSound.g ps 0) (h : (Forest.head.piece ps).Holds d seg) :
    ForestSound.X d sw (ForestSound.g ps 3) = ForestSound.X d sw (ForestSound.g ps 2) *
      after (fun i (_ : Unit) => ForestSound.gam d sw ps ^ i * ForestSound.wv d sw ps i)
        (ForestSound.rv d sw ps) (ForestSound.g ps 0) 0 () := by
  rw [ForestSound.head_check hd hone seg hw hk h, remaining]
  congr 1
  exact sumTo_congr fun i _ => by
    show ForestSound.weight d sw ps i * _ * _ = coef (ForestSound.rv d sw ps) (ForestSound.g ps 0) i * _
    rw [show ForestSound.weight d sw ps i = coef (ForestSound.rv d sw ps) (ForestSound.g ps 0) i
      from rfl]
    grind

/-- **Each table's claim cell from the rows' claim cell.** On a table
    satisfying `head`, with `K = ps[0]` index rounds over `2^K` tables `p_i`
    with weights `W_i`: if the batching coin in the cell `gamma` is not
    exceptional for the claims in the cells `sigma_i`, no round's coin in the
    cell `r_j` is in its round's `exc`, and the cell `claimOut` is `pair` of
    the combined table `sum_i e_i p_i` with the combined weight
    `sum_i e_i gamma^i W_i`, then `<p_i, W_i>` is the cell `sigma_i` for
    every `i < 2^K`. Hypotheses as for `ForestSound.head_claim` and
    `forest_claims`. -/
theorem head_tables (hd : d.Lawful) (seg : Nat → Seg) (hw : seg 0 = sw) (hk : 1 ≤ ForestSound.g ps 0)
    (h : (Forest.head.piece ps).Holds d seg) (idx : List ι) (p W : Nat → ι → E)
    (hg : batchExc (2 ^ ForestSound.g ps 0) (fun i => pair (p i) (W i) idx) (ForestSound.sig d sw ps)
      (ForestSound.gam d sw ps) = false)
    (fresh : ∀ j, j < ForestSound.g ps 0 →
      exc (ForestSound.g ps 0 - 1 - j) idx (after p (ForestSound.rv d sw ps) j)
        (after (fun i x => ForestSound.gam d sw ps ^ i * W i x) (ForestSound.rv d sw ps) j)
        (claims (sumTo (fun i => ForestSound.gam d sw ps ^ i * ForestSound.sig d sw ps i) (2 ^ ForestSound.g ps 0))
          (fun j => (ForestSound.round d sw ps j).1) (fun j => (ForestSound.round d sw ps j).2.1)
          (ForestSound.rv d sw ps) j)
        (ForestSound.round d sw ps j).1 (ForestSound.round d sw ps j).2.1 (ForestSound.rv d sw ps j) = false)
    (last : ForestSound.X d sw (Forest.claimOut (ForestSound.g ps 0) (ForestSound.g ps 4)) =
      pair (fun x => sumTo (fun i => coef (ForestSound.rv d sw ps) (ForestSound.g ps 0) i * p i x)
          (2 ^ ForestSound.g ps 0))
        (fun x => sumTo (fun i => coef (ForestSound.rv d sw ps) (ForestSound.g ps 0) i *
          (ForestSound.gam d sw ps ^ i * W i x)) (2 ^ ForestSound.g ps 0)) idx) :
    ∀ i, i < 2 ^ ForestSound.g ps 0 → pair (p i) (W i) idx = ForestSound.sig d sw ps i := by
  rw [head_claim_rounds hd seg hw hk h] at last
  exact forest_claims _ idx p W _ _ _ _ _ hg fresh last

#assert_std_axioms claims_sentAll head_claim_rounds head_weights_coef head_check_remaining head_tables

end rows

end PanZk.Zkvm.ForestIndex

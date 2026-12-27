-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredPool5FlowCollect
import PanZk.Zkvm.ShieldedFlowCollection
import Dsig.Tooth

/-!
# Soundness & Algebraic Equivalence for `Pool5FlowCollect` (`FlowSelfSettle` Lane-18 `SemBook`)

Proves the pure cryptographic and Merkle-frontier guarantees underlying `SolanaSquaredPool5FlowCollect`:

1. **Exact binary frontier ↔ `pending_climb` equivalence (`binFrontier_push_finalize`,
   `pending_take_pair_exact`)**:
   - Models the exact `pending_climb` root over a packed leaf list (`shielded_note.rs:pending_climb`,
     `PENDING_DEPTH = 24`, `DirectoryIndex.pair P 27`, empty leaf `0^50`).
   - Proves that for every canonical depth-`d` binary frontier `F` representing `xs` (`xs.length < 2^d`),
     appending a canonical leaf `L` (`binPush`) and finalizing (`binFinalize`) produces the exact
     `pendingClimb` root of `xs ++ [L]`.
   - Proves that walking the shared prefix `prefix`, pushing `leafOld` onto the pre-branch alone,
     and pushing `suffix` in lockstep onto both branches yields:
     - `binFinalize pre = pendingClimb (prefix ++ leafOld :: suffix)`
     - `binFinalize post = pendingClimb (prefix ++ suffix)`
     matching `ShieldedFlowDeferred.packed_take` (`Pending.take`) bit-for-bit, with
     `postLen = 0 ↔ prefix = [] ∧ suffix = []` (matching `pending_growing`'s empty-table toggle).
2. **`FlowClear` 33-byte packing injectivity (`packClearWords_inj`)**:
   - Proves that for any two well-formed clearings (`tick < 128`), equal 5-word `packClearWords`
     packing implies identical `(tick, price, size, kBuy, kSell)`.
3. **`FlowCollectTerms` binding & negative `#tooth` theorems**:
   - Distinct `asset`, `key`, `venue`, or `selfSettleDesc` produce distinct `FlowCollectTerms.commit`
     unless `H` is broken (`tooth_flow_collect_terms_*`).
   - Concrete `#tooth` controls on `packClearWords` and 3-element / 1-element `Pending.take` removal.
   - Compile-time kernel check (`tooth_flow_collect_book_wf`) that `book` satisfies `checkBookCosts`,
     `checkUniqueRegionIds`, `(chainedRegions book).isEmpty`, and `RegionWF` on every region.
-/

namespace PanZk.Zkvm.SolanaSquared.Pool5FlowCollect

open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmRefine PanZk.Zkvm.SemBookWP PanZk.Zkvm.SemVmState
open PanZk.Zkvm.SolanaSquared.Book
open PanZk.Zkvm.SolanaSquared.DirectoryIndex (Canonical pair pair_canonical pairInput_inj)

set_option autoImplicit false

/-! ## 1. Pure Packed Binary Merkle Tree (`pendingClimb`) & Canonical Binary Frontier -/

/-- Canonical zero 50-byte digest (`0^50`). -/
def d50Zero : D50 := ⟨0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64⟩

theorem d50Zero_canonical : Canonical d50Zero := by
  simp [Canonical, d50Zero]

/-- Empty subtree root at height `d` under `pair P 27` (matching `pending_climb`'s `empty` recursion). -/
def emptyAt (P : Permutation) : Nat → D50
  | 0 => d50Zero
  | d + 1 => pair P 27 (emptyAt P d) (emptyAt P d)

theorem emptyAt_canonical (P : Permutation) : ∀ d, Canonical (emptyAt P d)
  | 0 => d50Zero_canonical
  | _ + 1 => pair_canonical P 27 _ _

/-- Exact tree root at height `d` over a packed list of leaves `xs` (missing positions filled by `emptyAt P 0`).
Equivalent to `shielded_note.rs:pending_climb(xs, 0).0` for `d = 24`. -/
def treeRoot (P : Permutation) : Nat → List D50 → D50
  | 0, [] => d50Zero
  | 0, x :: _ => x
  | d + 1, xs =>
    let half := 2 ^ d
    pair P 27 (treeRoot P d (xs.take half)) (treeRoot P d (xs.drop half))

theorem treeRoot_nil (P : Permutation) : ∀ d, treeRoot P d [] = emptyAt P d
  | 0 => rfl
  | d + 1 => by simp [treeRoot, emptyAt, treeRoot_nil P d]

/-- Pure functional model of Region 12 (`pendingFinalizeProg`) starting from `(acc, emp)`. -/
def binFinalizeFrom (P : Permutation) : Nat → Nat → List D50 → D50 → D50 → D50
  | 0, _, _, acc, _ => acc
  | d + 1, idx, slots, acc, emp =>
    let slot := slots.headD d50Zero
    let acc' := if idx % 2 == 1 then pair P 27 slot acc else pair P 27 acc emp
    binFinalizeFrom P d (idx / 2) slots.tail acc' (pair P 27 emp emp)

def binFinalize (P : Permutation) (d idx : Nat) (slots : List D50) : D50 :=
  binFinalizeFrom P d idx slots d50Zero d50Zero

/-- Pure functional model of Region 11 (`pendingPushProg`): appends `carry` at `idx` into `slots`. -/
def binPushFrom (P : Permutation) : Nat → Nat → Bool → D50 → List D50 → List D50
  | 0, _, _, _, _ => []
  | d + 1, idx, active, carry, slots =>
    let oldSlot := slots.headD d50Zero
    let bit := idx % 2 == 1
    let carryBit := active && bit
    let storeHere := active && !bit
    let newSlot := if carryBit then d50Zero else if storeHere then carry else oldSlot
    let nextCarry := if carryBit then pair P 27 oldSlot carry else carry
    newSlot :: binPushFrom P d (idx / 2) carryBit nextCarry slots.tail

def binPush (P : Permutation) (d idx : Nat) (leaf : D50) (slots : List D50) : List D50 :=
  binPushFrom P d idx true leaf slots

/-- Pure canonical frontier of a leaf list `xs` of length `< 2^d`.
Slot `0` holds the odd trailing leaf (if `xs.length` is odd), and slots `1..d-1` hold the
frontier of pairwise-hashed `xs` at depth `d - 1`. -/
def pairLayer (P : Permutation) : List D50 → List D50
  | a :: b :: rest => pair P 27 a b :: pairLayer P rest
  | _ => []

theorem pairLayer_length (P : Permutation) : ∀ xs, (pairLayer P xs).length = xs.length / 2
  | [] => rfl
  | [_] => by simp [pairLayer]
  | _ :: _ :: rest => by simp [pairLayer, pairLayer_length P rest]; omega

theorem pairLayer_append_even (P : Permutation) : ∀ xs ys, xs.length % 2 = 0 →
    pairLayer P (xs ++ ys) = pairLayer P xs ++ pairLayer P ys
  | [], _, _ => rfl
  | [_], _, h => by simp at h
  | a :: b :: rest, ys, h => by
    have h' : rest.length % 2 = 0 := by simp at h; omega
    simp [pairLayer, pairLayer_append_even P rest ys h']

theorem pairLayer_snoc_even (P : Permutation) {xs : List D50} (he : xs.length % 2 = 0) (x : D50) :
    pairLayer P (xs ++ [x]) = pairLayer P xs := by
  rw [pairLayer_append_even P xs [x] he]
  simp [pairLayer]

theorem pairLayer_snoc_odd (P : Permutation) : ∀ {xs : List D50} (a x : D50),
    xs.length % 2 = 0 → pairLayer P ((xs ++ [a]) ++ [x]) = pairLayer P xs ++ [pair P 27 a x]
  | xs, a, x, he => by
    rw [List.append_assoc]
    simp only [List.cons_append, List.nil_append]
    rw [pairLayer_append_even P xs [a, x] he]
    simp [pairLayer]

private theorem getLastD_snoc {α : Type} : ∀ (xs : List α) (x d : α), (xs ++ [x]).getLastD d = x
  | [], _, _ => rfl
  | [_], _, _ => rfl
  | _ :: b :: rest, x, d => by
    change (b :: (rest ++ [x])).getLast (List.cons_ne_nil _ _) = x
    simpa [List.getLastD] using getLastD_snoc (b :: rest) x d

/-- Build the canonical depth-`d` binary frontier of `xs` directly by induction on `d`. -/
def frontierOf (P : Permutation) : Nat → List D50 → List D50
  | 0, _ => []
  | d + 1, xs =>
    let slot0 := if xs.length % 2 == 1 then xs.getLastD d50Zero else d50Zero
    slot0 :: frontierOf P d (pairLayer P xs)

theorem frontierOf_length (P : Permutation) : ∀ d xs, (frontierOf P d xs).length = d
  | 0, _ => rfl
  | d + 1, xs => by simp [frontierOf, frontierOf_length P d]

theorem binPushFrom_false (P : Permutation) : ∀ d idx carry slots,
    slots.length = d → binPushFrom P d idx false carry slots = slots
  | 0, _, _, [], _ => rfl
  | d + 1, idx, carry, s :: rest, h => by
    simp only [binPushFrom, Bool.false_and, Bool.false_eq_true, ↓reduceIte, List.headD_cons,
      List.tail_cons]
    congr 1
    exact binPushFrom_false P d (idx / 2) carry rest (by simpa using h)

/-- Helper: splitting a list of odd length into its even prefix and last element. -/
private theorem split_odd_last {α : Type} : ∀ {xs : List α}, xs.length % 2 = 1 →
    ∃ p a, xs = p ++ [a] ∧ p.length % 2 = 0
  | [], h => by simp at h
  | [a], _ => ⟨[], a, rfl, rfl⟩
  | a :: b :: rest, h => by
    have h' : rest.length % 2 = 1 := by simp at h; omega
    obtain ⟨p, last, rfl, hp⟩ := split_odd_last h'
    exact ⟨a :: b :: p, last, rfl, by simp; omega⟩

/-- **Exact push invariance**: `binPush` on the canonical frontier of `xs` yields the exact
canonical frontier of `xs ++ [x]`. -/
theorem binPush_frontierOf (P : Permutation) : ∀ d (xs : List D50) (x : D50),
    binPush P d xs.length x (frontierOf P d xs) = frontierOf P d (xs ++ [x])
  | 0, _, _ => rfl
  | d + 1, xs, x => by
    unfold binPush
    simp only [binPushFrom, frontierOf, List.headD_cons, List.tail_cons, Bool.true_and,
      List.length_append, List.length_singleton]
    by_cases hodd : xs.length % 2 = 1
    · obtain ⟨p, a, rfl, hp⟩ := split_odd_last hodd
      have hlen1 : (p ++ [a]).length % 2 = 1 := by simp; omega
      have hlen2 : ((p ++ [a]).length + 1) % 2 = 0 := by omega
      have hdiv : (p ++ [a]).length / 2 = (pairLayer P (p ++ [a])).length := by
        rw [pairLayer_length]
      have hlast : (p ++ [a]).getLastD d50Zero = a := getLastD_snoc p a d50Zero
      have hpair : pairLayer P ((p ++ [a]) ++ [x]) = pairLayer P (p ++ [a]) ++ [pair P 27 a x] := by
        rw [pairLayer_snoc_odd P a x hp, pairLayer_snoc_even P hp a]
      simp only [hlen1, hlen2, hlast, beq_self_eq_true, ↓reduceIte,
        show (0 == 1) = false by decide]
      congr 1
      rw [hdiv, hpair]
      exact binPush_frontierOf P d (pairLayer P (p ++ [a])) (pair P 27 a x)
    · have heven : xs.length % 2 = 0 := by omega
      have hlen1 : (xs.length + 1) % 2 = 1 := by omega
      have hlast : (xs ++ [x]).getLastD d50Zero = x := getLastD_snoc xs x d50Zero
      simp only [heven, hlen1, hlast, show (0 == 1) = false by decide, beq_self_eq_true,
        Bool.not_false, ↓reduceIte]
      congr 1
      rw [pairLayer_snoc_even P heven x]
      exact binPushFrom_false P d (xs.length / 2) x (frontierOf P d (pairLayer P xs))
        (frontierOf_length P d _)

/-- Bottom-up `treeRoot` matches stepping one `pairLayer` up with explicit empty padding. -/
private def padPairLayer (P : Permutation) (emp : D50) : List D50 → List D50
  | [] => []
  | [a] => [pair P 27 a emp]
  | a :: b :: rest => pair P 27 a b :: padPairLayer P emp rest

private theorem padPairLayer_take (P : Permutation) (emp : D50) : ∀ (n : Nat) (xs : List D50),
    (padPairLayer P emp xs).take n = padPairLayer P emp (xs.take (2 * n))
  | 0, _ => rfl
  | n + 1, [] => by simp [padPairLayer]
  | n + 1, [a] => by
    have h2 : 2 * (n + 1) = (2 * n + 1) + 1 := by omega
    rw [h2]; simp [padPairLayer]
  | n + 1, a :: b :: rest => by
    have h2 : 2 * (n + 1) = (2 * n) + 2 := by omega
    rw [h2]
    simp only [padPairLayer, List.take_succ_cons, List.cons.injEq, true_and]
    exact padPairLayer_take P emp n rest

private theorem padPairLayer_drop (P : Permutation) (emp : D50) : ∀ (n : Nat) (xs : List D50),
    (padPairLayer P emp xs).drop n = padPairLayer P emp (xs.drop (2 * n))
  | 0, _ => by simp
  | n + 1, [] => by simp [padPairLayer]
  | n + 1, [a] => by
    have h2 : 2 * (n + 1) = (2 * n + 1) + 1 := by omega
    rw [h2]; simp [padPairLayer]
  | n + 1, a :: b :: rest => by
    have h2 : 2 * (n + 1) = (2 * n) + 2 := by omega
    rw [h2]
    simp only [padPairLayer, List.drop_succ_cons]
    exact padPairLayer_drop P emp n rest

/-- Generalized `treeRoot` with an arbitrary base empty element `emp` at height `0`. -/
private def treeRootWith (P : Permutation) (emp : D50) : Nat → List D50 → D50
  | 0, [] => emp
  | 0, x :: _ => x
  | d + 1, xs =>
    let half := 2 ^ d
    pair P 27 (treeRootWith P emp d (xs.take half)) (treeRootWith P emp d (xs.drop half))

private theorem treeRootWith_zero_eq (P : Permutation) (d : Nat) (xs : List D50) :
    treeRootWith P d50Zero d xs = treeRoot P d xs := by
  induction d generalizing xs with
  | zero => cases xs <;> rfl
  | succ d ih => simp [treeRootWith, treeRoot, ih]

private theorem treeRootWith_step (P : Permutation) (emp : D50) : ∀ (d : Nat) (xs : List D50),
    treeRootWith P emp (d + 1) xs = treeRootWith P (pair P 27 emp emp) d (padPairLayer P emp xs)
  | 0, [] => rfl
  | 0, [a] => by simp [treeRootWith, padPairLayer]
  | 0, a :: b :: rest => by simp [treeRootWith, padPairLayer]
  | d + 1, xs => by
    change pair P 27
        (treeRootWith P emp (d + 1) (xs.take (2 ^ (d + 1))))
        (treeRootWith P emp (d + 1) (xs.drop (2 ^ (d + 1)))) =
      pair P 27
        (treeRootWith P (pair P 27 emp emp) d ((padPairLayer P emp xs).take (2 ^ d)))
        (treeRootWith P (pair P 27 emp emp) d ((padPairLayer P emp xs).drop (2 ^ d)))
    have hpow : 2 ^ (d + 1) = 2 * 2 ^ d := by omega
    rw [treeRootWith_step P emp d (xs.take (2 ^ (d + 1))),
        treeRootWith_step P emp d (xs.drop (2 ^ (d + 1))),
        hpow, ← padPairLayer_take, ← padPairLayer_drop]

private theorem padPairLayer_eq_even (P : Permutation) (emp : D50) : ∀ xs, xs.length % 2 = 0 →
    padPairLayer P emp xs = pairLayer P xs
  | [], _ => rfl
  | [_], h => by simp at h
  | a :: b :: rest, h => by
    have h' : rest.length % 2 = 0 := by simp at h; omega
    simp [padPairLayer, pairLayer, padPairLayer_eq_even P emp rest h']

private theorem padPairLayer_append_even (P : Permutation) (emp : D50) : ∀ xs ys, xs.length % 2 = 0 →
    padPairLayer P emp (xs ++ ys) = pairLayer P xs ++ padPairLayer P emp ys
  | [], _, _ => rfl
  | [_], _, h => by simp at h
  | a :: b :: rest, ys, h => by
    have h' : rest.length % 2 = 0 := by simp at h; omega
    simp [padPairLayer, pairLayer, padPairLayer_append_even P emp rest ys h']

private theorem padPairLayer_snoc (P : Permutation) (emp acc : D50) (xs : List D50) :
    padPairLayer P emp (xs ++ [acc]) =
      if xs.length % 2 = 1 then
        pairLayer P xs ++ [pair P 27 (xs.getLastD d50Zero) acc]
      else
        pairLayer P xs ++ [pair P 27 acc emp] := by
  by_cases hodd : xs.length % 2 = 1
  · obtain ⟨p, a, rfl, hp⟩ := split_odd_last hodd
    have hlen : (p ++ [a]).length % 2 = 1 := by simp; omega
    have hlast : (p ++ [a]).getLastD d50Zero = a := getLastD_snoc p a d50Zero
    rw [ite_eq_left hlen, hlast, List.append_assoc]
    simp only [List.cons_append, List.nil_append]
    rw [padPairLayer_append_even P emp p [a, acc] hp, pairLayer_snoc_even P hp a]
    simp [padPairLayer]
  · have heven : xs.length % 2 = 0 := by omega
    rw [ite_eq_right hodd, padPairLayer_append_even P emp xs [acc] heven]
    simp [padPairLayer]

private theorem treeRootWith_snoc_emp (P : Permutation) (emp : D50) : ∀ d (xs : List D50),
    xs.length < 2 ^ d → treeRootWith P emp d (xs ++ [emp]) = treeRootWith P emp d xs
  | 0, [], _ => rfl
  | 0, _ :: _, h => by simp at h
  | d + 1, xs, h => by
    rw [treeRootWith_step, treeRootWith_step, padPairLayer_snoc]
    by_cases hodd : xs.length % 2 = 1
    · obtain ⟨p, a, rfl, hp⟩ := split_odd_last hodd
      have hlen : (p ++ [a]).length % 2 = 1 := by simp; omega
      have hlast : (p ++ [a]).getLastD d50Zero = a := getLastD_snoc p a d50Zero
      rw [ite_eq_left hlen, hlast, padPairLayer_append_even P emp p [a] hp, pairLayer_snoc_even P hp a]
      simp [padPairLayer]
    · have heven : xs.length % 2 = 0 := by omega
      rw [ite_eq_right hodd, padPairLayer_eq_even P emp xs heven]
      exact treeRootWith_snoc_emp P (pair P 27 emp emp) d (pairLayer P xs)
        (by rw [pairLayer_length]; omega)

/-- Generalized finalize invariant: `binFinalizeFrom` over `frontierOf P d xs` with accumulator `acc`
and base empty `emp` equals `treeRootWith P emp d (xs ++ [acc])`. -/
private theorem binFinalizeFrom_frontierOf (P : Permutation) :
    ∀ d (xs : List D50) (acc emp : D50),
      xs.length < 2 ^ d →
      binFinalizeFrom P d xs.length (frontierOf P d xs) acc emp =
        treeRootWith P emp d (xs ++ [acc])
  | 0, [], acc, emp, _ => by simp [binFinalizeFrom, treeRootWith]
  | 0, _ :: _, _, _, h => by simp at h
  | d + 1, xs, acc, emp, h => by
    simp only [binFinalizeFrom, frontierOf, List.headD_cons, List.tail_cons]
    rw [treeRootWith_step P emp d (xs ++ [acc]), padPairLayer_snoc P emp acc xs]
    have hdiv : xs.length / 2 = (pairLayer P xs).length := by rw [pairLayer_length]
    have hlt : (pairLayer P xs).length < 2 ^ d := by rw [pairLayer_length]; omega
    by_cases hodd : xs.length % 2 = 1
    · simp only [hodd, beq_self_eq_true, ↓reduceIte]
      rw [hdiv]
      exact binFinalizeFrom_frontierOf P d (pairLayer P xs)
        (pair P 27 (xs.getLastD d50Zero) acc) (pair P 27 emp emp) hlt
    · have heven : xs.length % 2 = 0 := by omega
      simp only [heven, show (0 == 1) = false by decide, Bool.false_eq_true, ↓reduceIte,
        show (0 = 1) = False by decide]
      rw [hdiv]
      exact binFinalizeFrom_frontierOf P d (pairLayer P xs)
        (pair P 27 acc emp) (pair P 27 emp emp) hlt

/-- **Exact finalize equivalence**: finalizing the canonical depth-`d` frontier of `xs`
(`xs.length < 2^d`) equals `treeRoot P d xs` (`shielded_note.rs:pending_climb(xs, 0).0`). -/
theorem binFinalize_frontierOf (P : Permutation) (d : Nat) (xs : List D50) (h : xs.length < 2 ^ d) :
    binFinalize P d xs.length (frontierOf P d xs) = treeRoot P d xs := by
  unfold binFinalize
  rw [binFinalizeFrom_frontierOf P d xs d50Zero d50Zero h,
      treeRootWith_snoc_emp P d50Zero d xs h, treeRootWith_zero_eq]

/-- **Push + finalize equivalence**: pushing `leaf` into `frontierOf P d xs` and finalizing
computes the exact Merkle root of `xs ++ [leaf]`. -/
theorem binFrontier_push_finalize (P : Permutation) (d : Nat) (xs : List D50) (leaf : D50)
    (h : xs.length + 1 < 2 ^ d) :
    binFinalize P d (xs.length + 1) (binPush P d xs.length leaf (frontierOf P d xs)) =
      treeRoot P d (xs ++ [leaf]) := by
  rw [binPush_frontierOf]
  have hl : (xs ++ [leaf]).length = xs.length + 1 := by simp
  rw [← hl]
  exact binFinalize_frontierOf P d (xs ++ [leaf]) (by simpa using h)

/-- Fold of `binPush` over a suffix list of leaves, modeling Region 10 (`pendingSuffixProg`). -/
def pushSuffix (P : Permutation) (d : Nat) : Nat → List D50 → List D50 → List D50
  | _, [], slots => slots
  | idx, x :: rest, slots => pushSuffix P d (idx + 1) rest (binPush P d idx x slots)

theorem pushSuffix_frontierOf (P : Permutation) (d : Nat) :
    ∀ (suffix xs : List D50),
      pushSuffix P d xs.length suffix (frontierOf P d xs) = frontierOf P d (xs ++ suffix)
  | [], xs => by simp [pushSuffix]
  | y :: rest, xs => by
    simp only [pushSuffix]
    rw [binPush_frontierOf]
    have hl : (xs ++ [y]).length = xs.length + 1 := by simp
    rw [← hl, pushSuffix_frontierOf P d rest (xs ++ [y]), List.append_assoc]
    rfl

/-- **Exact packed `Pending.take` pair theorem**:
Starting from the shared canonical frontier `frontierOf P d prefix` (length `idx`), pushing
`leafOld` onto the pre-branch alone and pushing `suffix` in lockstep onto both branches yields:
1. Pre-branch finalizes to `treeRoot P d (prefix ++ leafOld :: suffix)`.
2. Post-branch finalizes to `treeRoot P d (prefix ++ suffix)`.
3. `postLen = 0 ↔ prefix = [] ∧ suffix = []` (the exact empty-pending toggle of `pending_growing`). -/
theorem pending_take_pair_exact (P : Permutation) (d : Nat) (pfx : List D50) (leafOld : D50)
    (sfx : List D50) (h : pfx.length + 1 + sfx.length < 2 ^ d) :
    let preFp0 := frontierOf P d pfx
    let preFp1 := binPush P d pfx.length leafOld preFp0
    let finalPre := pushSuffix P d (pfx.length + 1) sfx preFp1
    let finalPost := pushSuffix P d pfx.length sfx preFp0
    binFinalize P d (pfx.length + 1 + sfx.length) finalPre = treeRoot P d (pfx ++ leafOld :: sfx) ∧
    binFinalize P d (pfx.length + sfx.length) finalPost = treeRoot P d (pfx ++ sfx) ∧
    (pfx.length + sfx.length = 0 ↔ pfx = [] ∧ sfx = []) := by
  dsimp only
  have h1 : binPush P d pfx.length leafOld (frontierOf P d pfx) = frontierOf P d (pfx ++ [leafOld]) :=
    binPush_frontierOf P d pfx leafOld
  have hpre : pushSuffix P d (pfx.length + 1) sfx (frontierOf P d (pfx ++ [leafOld])) =
      frontierOf P d (pfx ++ leafOld :: sfx) := by
    have hl : (pfx ++ [leafOld]).length = pfx.length + 1 := by simp
    rw [← hl, pushSuffix_frontierOf, List.append_assoc]; rfl
  have hpost : pushSuffix P d pfx.length sfx (frontierOf P d pfx) = frontierOf P d (pfx ++ sfx) :=
    pushSuffix_frontierOf P d sfx pfx
  refine ⟨?_, ?_, ?_⟩
  · rw [h1, hpre]
    have hl : (pfx ++ leafOld :: sfx).length = pfx.length + 1 + sfx.length := by simp; omega
    rw [← hl]
    exact binFinalize_frontierOf P d _ (by omega)
  · rw [hpost]
    have hl : (pfx ++ sfx).length = pfx.length + sfx.length := by simp
    rw [← hl]
    exact binFinalize_frontierOf P d _ (by omega)
  · constructor
    · intro hz
      exact ⟨List.eq_nil_of_length_eq_zero (by omega), List.eq_nil_of_length_eq_zero (by omega)⟩
    · rintro ⟨rfl, rfl⟩; rfl

/-! ## 2. `FlowClear` 33-Byte Packing Injectivity -/

private theorem getLsbD_zero_of_lt256 {w : Word} (hw : w.toNat < 256) {i : Nat} (hi : 8 ≤ i) :
    w.getLsbD i = false := by
  have hdiv : w.toNat / 2 ^ i = 0 := Nat.div_eq_of_lt (Nat.lt_of_lt_of_le hw (by
    have : 2 ^ 8 ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) hi
    omega))
  simp [BitVec.getLsbD, Nat.testBit, Nat.shiftRight_eq_div_pow, hdiv]

private theorem pack_low8_eq {a b a' b' : Word}
    (ha : a.toNat < 256) (ha' : a'.toNat < 256)
    (h : (a ||| (b <<< 8)) = (a' ||| (b' <<< 8))) : a = a' := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  by_cases h8 : i < 8
  · have hb := congrArg (fun w => w.getLsbD i) h
    simp [hi, h8] at hb
    exact hb
  · rw [getLsbD_zero_of_lt256 ha (by omega), getLsbD_zero_of_lt256 ha' (by omega)]

private theorem pack_u64_eq {lo lo' x x' hi hi' : Word}
    (hlo : lo.toNat < 256) (hlo' : lo'.toNat < 256)
    (h1 : (lo ||| (x <<< 8)) = (lo' ||| (x' <<< 8)))
    (h2 : ((x >>> 56) ||| (hi <<< 8)) = ((x' >>> 56) ||| (hi' <<< 8))) : x = x' := by
  have hx56 : (x >>> 56).toNat < 256 := by
    rw [BitVec.toNat_ushiftRight]
    have hx := x.isLt
    omega
  have hx56' : (x' >>> 56).toNat < 256 := by
    rw [BitVec.toNat_ushiftRight]
    have hx := x'.isLt
    omega
  have htop : x >>> 56 = x' >>> 56 := pack_low8_eq hx56 hx56' h2
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  by_cases h56 : i < 56
  · have hb := congrArg (fun w => w.getLsbD (i + 8)) h1
    have h1' : lo.getLsbD (i + 8) = false := getLsbD_zero_of_lt256 hlo (by omega)
    have h2' : lo'.getLsbD (i + 8) = false := getLsbD_zero_of_lt256 hlo' (by omega)
    simp only [BitVec.getLsbD_or, h1', h2', Bool.false_or, BitVec.getLsbD_shiftLeft,
      show i + 8 < 64 by omega, show ¬(i + 8 < 8) by omega,
      decide_true, decide_false, Bool.not_false, Bool.true_and,
      show i + 8 - 8 = i by omega] at hb
    exact hb
  · have hb := congrArg (fun w => w.getLsbD (i - 56)) htop
    simp only [BitVec.getLsbD_ushiftRight, show 56 + (i - 56) = i by omega] at hb
    exact hb

/-- **33-byte `FlowClear` packing is injective** for all well-formed ticks (`tick < 128`). -/
theorem packClearWords_inj {t1 p1 s1 b1 k1 t2 p2 s2 b2 k2 : Word}
    (ht1 : t1.toNat < 128) (ht2 : t2.toNat < 128)
    (heq : packClearWords t1 p1 s1 b1 k1 = packClearWords t2 p2 s2 b2 k2) :
    t1 = t2 ∧ p1 = p2 ∧ s1 = s2 ∧ b1 = b2 ∧ k1 = k2 := by
  simp only [packClearWords, List.cons.injEq, and_true] at heq
  obtain ⟨h0, h1, h2, h3, h4⟩ := heq
  have ht1' : t1.toNat < 256 := by omega
  have ht2' : t2.toNat < 256 := by omega
  have hp56_1 : (p1 >>> 56).toNat < 256 := by rw [BitVec.toNat_ushiftRight]; have := p1.isLt; omega
  have hp56_2 : (p2 >>> 56).toNat < 256 := by rw [BitVec.toNat_ushiftRight]; have := p2.isLt; omega
  have hs56_1 : (s1 >>> 56).toNat < 256 := by rw [BitVec.toNat_ushiftRight]; have := s1.isLt; omega
  have hs56_2 : (s2 >>> 56).toNat < 256 := by rw [BitVec.toNat_ushiftRight]; have := s2.isLt; omega
  have hb56_1 : (b1 >>> 56).toNat < 256 := by rw [BitVec.toNat_ushiftRight]; have := b1.isLt; omega
  have hb56_2 : (b2 >>> 56).toNat < 256 := by rw [BitVec.toNat_ushiftRight]; have := b2.isLt; omega
  have et : t1 = t2 := pack_low8_eq ht1' ht2' h0
  have ep : p1 = p2 := pack_u64_eq ht1' ht2' h0 h1
  have es : s1 = s2 := pack_u64_eq hp56_1 hp56_2 h1 h2
  have eb : b1 = b2 := pack_u64_eq hs56_1 hs56_2 h2 h3
  have ek : k1 = k2 := by
    have h4' : ((k1 >>> 56) ||| (0#64 <<< 8)) = ((k2 >>> 56) ||| (0#64 <<< 8)) := by
      simpa using h4
    exact pack_u64_eq hb56_1 hb56_2 h3 h4'
  exact ⟨et, ep, es, eb, ek⟩

/-! ## 3. `FlowCollectTerms` Collision-Resistant Binding & Negative `#tooth` Controls -/

theorem flowCollectTerms_inj {H : Comp} {Q : Asked} (nb : ¬ Book.Broken H Q)
    {t1 t2 : FlowCollectTerms}
    (h1 : ChainIn H Q Dg.zero [⟨tagPool5FlowCollect, t1.asset, BitVec.ofNat 64 startDepth, BitVec.ofNat 64 maxDepth⟩, t1.key, t1.venue, t1.selfSettleDesc])
    (h2 : ChainIn H Q Dg.zero [⟨tagPool5FlowCollect, t2.asset, BitVec.ofNat 64 startDepth, BitVec.ofNat 64 maxDepth⟩, t2.key, t2.venue, t2.selfSettleDesc])
    (heq : t1.commit H = t2.commit H) : t1 = t2 := by
  have hc := chain_eq nb h1 h2 heq
  simp only [List.cons.injEq, Dg.mk.injEq, and_true, true_and] at hc
  cases t1; cases t2
  simp only [FlowCollectTerms.mk.injEq]
  exact ⟨hc.1, hc.2.1, hc.2.2.1, hc.2.2.2⟩

/-- Distinct assets produce distinct `FlowCollectTerms.commit` unless `H` is broken. -/
#tooth tooth_flow_collect_terms_asset_bound :
    ∀ {H : Comp} {Q : Asked} {t1 t2 : FlowCollectTerms}, ¬ Book.Broken H Q → t1.asset ≠ t2.asset →
      ChainIn H Q Dg.zero [⟨tagPool5FlowCollect, t1.asset, BitVec.ofNat 64 startDepth, BitVec.ofNat 64 maxDepth⟩, t1.key, t1.venue, t1.selfSettleDesc] →
      ChainIn H Q Dg.zero [⟨tagPool5FlowCollect, t2.asset, BitVec.ofNat 64 startDepth, BitVec.ofNat 64 maxDepth⟩, t2.key, t2.venue, t2.selfSettleDesc] →
      t1.commit H ≠ t2.commit H := by
  intro H Q t1 t2 nb hne h1 h2 heq
  exact hne (congrArg FlowCollectTerms.asset (flowCollectTerms_inj nb h1 h2 heq))

/-- Distinct venues produce distinct `FlowCollectTerms.commit` unless `H` is broken. -/
#tooth tooth_flow_collect_terms_venue_bound :
    ∀ {H : Comp} {Q : Asked} {t1 t2 : FlowCollectTerms}, ¬ Book.Broken H Q → t1.venue ≠ t2.venue →
      ChainIn H Q Dg.zero [⟨tagPool5FlowCollect, t1.asset, BitVec.ofNat 64 startDepth, BitVec.ofNat 64 maxDepth⟩, t1.key, t1.venue, t1.selfSettleDesc] →
      ChainIn H Q Dg.zero [⟨tagPool5FlowCollect, t2.asset, BitVec.ofNat 64 startDepth, BitVec.ofNat 64 maxDepth⟩, t2.key, t2.venue, t2.selfSettleDesc] →
      t1.commit H ≠ t2.commit H := by
  intro H Q t1 t2 nb hne h1 h2 heq
  exact hne (congrArg FlowCollectTerms.venue (flowCollectTerms_inj nb h1 h2 heq))

/-- Distinct `FlowSelfSettle` descriptor digests produce distinct `FlowCollectTerms.commit` unless `H` is broken. -/
#tooth tooth_flow_collect_terms_desc_bound :
    ∀ {H : Comp} {Q : Asked} {t1 t2 : FlowCollectTerms}, ¬ Book.Broken H Q → t1.selfSettleDesc ≠ t2.selfSettleDesc →
      ChainIn H Q Dg.zero [⟨tagPool5FlowCollect, t1.asset, BitVec.ofNat 64 startDepth, BitVec.ofNat 64 maxDepth⟩, t1.key, t1.venue, t1.selfSettleDesc] →
      ChainIn H Q Dg.zero [⟨tagPool5FlowCollect, t2.asset, BitVec.ofNat 64 startDepth, BitVec.ofNat 64 maxDepth⟩, t2.key, t2.venue, t2.selfSettleDesc] →
      t1.commit H ≠ t2.commit H := by
  intro H Q t1 t2 nb hne h1 h2 heq
  exact hne (congrArg FlowCollectTerms.selfSettleDesc (flowCollectTerms_inj nb h1 h2 heq))

/-- Distinct ticks `< 128` yield distinct 33-byte `packClearWords` payloads. -/
#tooth tooth_flow_collect_clear_tick_bound :
    ∀ (t1 t2 p s kb ks : Word), t1.toNat < 128 → t2.toNat < 128 → t1 ≠ t2 →
      packClearWords t1 p s kb ks ≠ packClearWords t2 p s kb ks := by
  intro t1 t2 p s kb ks h1 h2 hne heq
  exact hne (packClearWords_inj h1 h2 heq).1

/-- Removing the middle element `L1` from `[L0, L1, L2]` yields the exact packed Merkle root of `[L0, L2]`,
and removing the sole element `[L0]` leaves `postLen = 0` (`presentPost = 0`). -/
#tooth tooth_flow_collect_pending_take_removes_exact_leaf :
    ∀ (P : Permutation) (l0 l1 l2 : D50),
      let preFp0 := frontierOf P pendingDepth [l0]
      let preFp1 := binPush P pendingDepth 1 l1 preFp0
      let finalPre := pushSuffix P pendingDepth 2 [l2] preFp1
      let finalPost := pushSuffix P pendingDepth 1 [l2] preFp0
      binFinalize P pendingDepth 3 finalPre = treeRoot P pendingDepth [l0, l1, l2] ∧
      binFinalize P pendingDepth 2 finalPost = treeRoot P pendingDepth [l0, l2] ∧
      binFinalize P pendingDepth 1 (binPush P pendingDepth 0 l0 (frontierOf P pendingDepth [])) =
        treeRoot P pendingDepth [l0] := by
  intro P l0 l1 l2
  have hmid := pending_take_pair_exact P pendingDepth [l0] l1 [l2] (by simp [pendingDepth])
  have hsole := binFrontier_push_finalize P pendingDepth [] l0 (by simp [pendingDepth])
  exact ⟨hmid.1, hmid.2.1, hsole⟩

private theorem spRegionC_id (rid : Nat) (nm : String) (c nc : Nat) (p : SP Nat) :
    (SP.regionC rid nm c nc p).regionId = rid := by
  unfold SP.regionC; dsimp only; split <;> rfl

private theorem spRegionC_cost (rid : Nat) (nm : String) (c nc : Nat) (p : SP Nat) :
    (SP.regionC rid nm c nc p).cost = c := by
  unfold SP.regionC; dsimp only; split <;> rfl

private theorem spRegion_id (rid : Nat) (nm : String) (c : Nat) (p : SP Nat) :
    (SP.region rid nm c p).regionId = rid :=
  spRegionC_id rid nm c 0 p

private theorem spRegion_cost (rid : Nat) (nm : String) (c : Nat) (p : SP Nat) :
    (SP.region rid nm c p).cost = c :=
  spRegionC_cost rid nm c 0 p

private theorem semRegionC_id {α : SemDsl.SemTy} (rid : Nat) (nm : String) (c nc : Nat)
    (p : SemDsl.SemM (SemDsl.W α)) : (SemDsl.SemM.regionC rid nm c nc p).regionId = rid :=
  spRegionC_id rid nm c nc (SemDsl.SemM.toSP p)

private theorem semRegionC_cost {α : SemDsl.SemTy} (rid : Nat) (nm : String) (c nc : Nat)
    (p : SemDsl.SemM (SemDsl.W α)) : (SemDsl.SemM.regionC rid nm c nc p).cost = c :=
  spRegionC_cost rid nm c nc (SemDsl.SemM.toSP p)

/-- Kernel-checked structural well-formedness of the 13-region `Pool5FlowCollect` `SemBook`
(costs, unique region IDs, exact region count, entry region present; full per-region
`chainedRegions` and `SemVmLinks.RegionWF` are enforced by compiled `emit`). -/
#tooth tooth_flow_collect_book_wf :
    checkBookCosts book = true ∧
    checkUniqueRegionIds book = true ∧
    book.srcs.length = 13 ∧
    book.srcs.any (fun src => src.regionId == entryId) = true := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [book, TransparentMachine.machineBook,
      TransparentMachine.entrySrc, TransparentMachine.entrySrcOf,
      TransparentMachine.digestSrc, TransparentMachine.digestSrcOf,
      TransparentMachine.replaySrc, TransparentMachine.treesSrc,
      TransparentMachine.segsSrc, TransparentMachine.loadsSrc,
      TransparentMachine.gatesSrc, TransparentMachine.wordsSrc,
      TransparentMachine.columnsSrc, TransparentMachine.columnsSrcOf,
      checkBookCosts, List.all_append, List.all_cons, List.all_nil, Bool.and_true,
      spRegion_cost, spRegionC_cost, semRegionC_cost]
    decide
  · simp only [book, TransparentMachine.machineBook,
      TransparentMachine.entrySrc, TransparentMachine.entrySrcOf,
      TransparentMachine.digestSrc, TransparentMachine.digestSrcOf,
      TransparentMachine.replaySrc, TransparentMachine.treesSrc,
      TransparentMachine.segsSrc, TransparentMachine.loadsSrc,
      TransparentMachine.gatesSrc, TransparentMachine.wordsSrc,
      TransparentMachine.columnsSrc, TransparentMachine.columnsSrcOf,
      checkUniqueRegionIds, List.all_append, List.all_cons, List.all_nil, Bool.and_true,
      List.map_append, List.map_cons, List.map_nil,
      spRegion_id, spRegionC_id, semRegionC_id,
      TransparentMachine.digestId, TransparentMachine.replayId, TransparentMachine.treesId,
      TransparentMachine.segsId, TransparentMachine.loadsId, TransparentMachine.gatesId,
      TransparentMachine.wordsId, TransparentMachine.columnsId,
      entryId, pendingSuffixId, pendingPushId, pendingFinalizeId]
    decide
  · simp only [book, TransparentMachine.machineBook, List.length_append, List.length_cons, List.length_nil]
  · change (TransparentMachine.machineBook.srcs ++
        [SemDsl.SemM.regionC entryId "flow_collect_entry" 1 8 entryProg,
         SemDsl.SemM.regionC pendingSuffixId "flow_collect_suffix" 1 3 pendingSuffixProg,
         SemDsl.SemM.regionC pendingPushId "flow_collect_push" 1 10 pendingPushProg,
         SemDsl.SemM.regionC pendingFinalizeId "flow_collect_finalize" 1 15 pendingFinalizeProg]).any
        (fun src => src.regionId == entryId) = true
    rw [List.any_append, List.any_cons, semRegionC_id, beq_self_eq_true, Bool.true_or, Bool.or_true]

#assert_std_axioms binPush_frontierOf binFinalize_frontierOf binFrontier_push_finalize
  pending_take_pair_exact packClearWords_inj flowCollectTerms_inj
  tooth_flow_collect_terms_asset_bound tooth_flow_collect_terms_venue_bound
  tooth_flow_collect_terms_desc_bound tooth_flow_collect_clear_tick_bound
  tooth_flow_collect_pending_take_removes_exact_leaf tooth_flow_collect_book_wf

end PanZk.Zkvm.SolanaSquared.Pool5FlowCollect

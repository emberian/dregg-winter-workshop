import Dsig.Piop.TwistOneBit
import Dsig.Spine.CarriedMatrixClaim
import PanZk.Zkvm.BinExtVole

/-!
# Public incidence matrix for Sheetpan copy and XOR constraints

A rule list is flattened into one entry per (rule index, tuple index).
Each operand has a global word base (including its offset within the
tuple) and an independent log stride. The low bit separates the two
planes. A copy contributes to both planes, a triple to plane one.
Multiplicity is preserved even if two operands have identical addresses.

The resulting matrix depends only on this registered wiring and the
dimensions. Its claim is in the same bit-list convention as the public
matrix folding protocol. Correct extraction of the entries from the
registered Rust layout remains an implementation obligation.
-/
namespace PanZk.Zkvm.LinkMatrix

open Dsig.Piop Dsig.Piop.Twist CommRingOps LawfulCommRing
open Dsig.Spine.CarriedMatrixClaim
set_option autoImplicit false

variable {R : Type} [LawfulCommRing R]

/-- A single nonzero address in a Boolean table. -/
def spike (a x : Nat) : R := bitVal (decide (x = a))

private theorem at_addr (q : List R) (a : Nat) (ha : a < 2^q.length) :
    mle (spike a) q = eqTab q a := by
  rw [← sum_eq_mul_eq_mle, ← sumTo_ind_mul (eqTab q) a _ ha]
  apply sumTo_congr
  intro i _
  exact mul_comm _ _

/-- Attach a low address axis. -/
def atIndex (bits i : Nat) (v : Nat → R) (x : Nat) : R :=
  mul (spike i (x % 2^bits)) (v (x / 2^bits))

private theorem split_index (l h : List R) (a : Nat) (ha : a < 2^l.length) (v : Nat → R) :
    mle (atIndex l.length a v) (l ++ h) = mul (eqTab l a) (mle v h) := by
  rw [mle_append, ← mle_scale]
  apply mle_congr
  intro j _
  rw [← at_addr l a ha, ← mle_scale_right]
  apply mle_congr
  intro i hi
  simp only [atIndex, mod_low _ _ _ hi, div_low _ _ _ hi]

/-- The bit-list MLE used by the accumulator agrees with the packed
    little-endian MLE used for table queries, at every field point. -/
theorem packed (q : List R) (v : Nat → R) :
    Dsig.Category.mle q (fun bs => v (bitIndex bs)) = mle v q := by
  induction q generalizing v with
  | nil => rfl
  | cons x xs ih =>
    rw [Dsig.Category.mle]
    change add (Dsig.Category.mle xs (fun bs => v (0 + 2 * bitIndex bs)))
        (mul x (sub (Dsig.Category.mle xs (fun bs => v (1 + 2 * bitIndex bs)))
                    (Dsig.Category.mle xs (fun bs => v (0 + 2 * bitIndex bs))))) =
      mle (foldLow v x) xs
    simp only [Nat.zero_add, Nat.add_comm 1]
    rw [ih (fun j => v (2 * j)), ih (fun j => v (2 * j + 1))]
    unfold foldLow
    rw [mle_add, mle_scale, mle_sub]

structure Arm where
  base : Nat
  logStride : Nat

def Arm.addr (a : Arm) (lane : Nat) : Nat := a.base + 2^a.logStride * lane

structure Shape where
  pair : Nat
  lane : Nat
  rule : Nat
  word : Nat

structure Query (R : Type) where
  beta : R
  pair : List R
  lane : List R
  rule : List R
  word : List R

def Query.shape (q : Query R) : Shape :=
  ⟨q.pair.length,q.lane.length,q.rule.length,q.word.length⟩

def Query.point (q : Query R) : List R :=
  q.beta :: (q.pair ++ (q.lane ++ (q.rule ++ q.word)))

/-- One registered operand, prior to applying the selector bit. -/
def column (s : Shape) (p r count : Nat) (a : Arm) (x : Nat) : R :=
  atIndex s.pair p (fun y =>
    sumTo (fun l => atIndex s.lane l (atIndex s.rule r (spike (a.addr l))) y) count) x

/-- The semantic sum computed by eval_strided_word_sum. -/
def strided (q : Query R) (count : Nat) (a : Arm) : R :=
  sumTo (fun l => mul (eqTab q.lane l) (eqTab q.word (a.addr l))) count

theorem column_mle (q : Query R) (p r n : Nat) (a : Arm)
    (hp : p < 2^q.pair.length) (hr : r < 2^q.rule.length)
    (hn : n ≤ 2^q.lane.length) (ha : ∀ l, l < n → a.addr l < 2^q.word.length) :
    mle (column q.shape p r n a) (q.pair ++ (q.lane ++ (q.rule ++ q.word))) =
      mul (mul (eqTab q.rule r) (eqTab q.pair p)) (strided q n a) := by
  unfold column Query.shape strided
  rw [split_index _ _ _ hp, mle_sumTo (fun l =>
      atIndex q.lane.length l (atIndex q.rule.length r (spike (a.addr l))))]
  rw [mul_comm (eqTab q.rule r), mul_assoc]
  apply congrArg (mul (eqTab q.pair p))
  rw [← sumTo_mul_left]
  apply sumTo_congr
  intro l hl
  rw [split_index _ _ _ (Nat.lt_of_lt_of_le hl hn), split_index _ _ _ hr, at_addr _ _ (ha l hl),
      ← mul_assoc, mul_comm (eqTab q.lane l), mul_assoc]

/-- Range operands occupy both selector planes. A triple occupies only
    plane one. Ranges and triples may share the same row and tuple index. -/
def liftPlane (triple : Bool) (v : Nat → R) (x : Nat) : R :=
  if triple then atIndex 1 1 v x else v (x / 2)

theorem plane_mle (b : R) (q : List R) (triple : Bool) (v : Nat → R) :
    mle (liftPlane triple v) (b :: q) =
      if triple then mul b (mle v q) else mle v q := by
  cases triple
  · change mle (foldLow (fun x => v (x / 2)) b) q = mle v q
    apply mle_congr
    intro x _
    simp only [foldLow, show 2*x / 2 = x by omega, show (2*x+1)/2 = x by omega,
      LawfulCommRing.sub_self, LawfulCommRing.mul_zero, add_zero]
  · change mle (atIndex [b].length 1 v) ([b] ++ q) = mul b (mle v q)
    rw [split_index [b] q 1 (by simp) v]
    simp [eqTab, mul_one]

/-- Tuple indices are the occurrence numbers from the key, not deduplicated
    addresses. An optional third operand tags the triple family. -/
structure Entry where
  pair : Nat
  rule : Nat
  count : Nat
  a : Arm
  b : Arm
  c : Option Arm

def Entry.Valid (e : Entry) (s : Shape) : Prop :=
  e.pair < 2^s.pair ∧ e.rule < 2^s.rule ∧ e.count ≤ 2^s.lane ∧
  (∀ l, l < e.count → e.a.addr l < 2^s.word) ∧
  (∀ l, l < e.count → e.b.addr l < 2^s.word) ∧
  (∀ arm, e.c = some arm → ∀ l, l < e.count → arm.addr l < 2^s.word)

/-- The last active address is maximal since the stride is positive.
An empty arm has no address to check. -/
def Arm.within (a : Arm) (count bits : Nat) : Bool :=
  count == 0 || decide (a.addr (count - 1) < 2 ^ bits)

theorem Arm.addr_lt_of_within {a : Arm} {count bits : Nat} (ok : a.within count bits = true)
    (l : Nat) (hl : l < count) : a.addr l < 2 ^ bits := by
  simp only [within, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at ok
  exact Nat.lt_of_le_of_lt
    (Nat.add_le_add_left (Nat.mul_le_mul_left (2 ^ a.logStride) (show l ≤ count - 1 by omega)) a.base)
    (ok.resolve_left (by omega))

/-- Check the occurrence, rule, lane capacity and at most three endpoints, without
enumerating a potentially large number of lanes. -/
def Entry.checkShape (e : Entry) (s : Shape) : Bool :=
  decide (e.pair < 2^s.pair ∧ e.rule < 2^s.rule ∧ e.count ≤ 2^s.lane) &&
  e.a.within e.count s.word && e.b.within e.count s.word &&
  (match e.c with | none => true | some c => c.within e.count s.word)

theorem Entry.valid_of_checkShape {e : Entry} {s : Shape} (h : e.checkShape s = true) : e.Valid s := by
  simp only [checkShape, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨p, r, n⟩, a⟩, b⟩, c⟩ := h
  refine ⟨p, r, n, Arm.addr_lt_of_within a, Arm.addr_lt_of_within b, fun arm eq => ?_⟩
  rw [eq] at c
  exact Arm.addr_lt_of_within c

def Entry.incidence (e : Entry) (s : Shape) : Nat → R :=
  let v := column (R := R) s e.pair e.rule e.count
  match e.c with
  | none => liftPlane false (fun x => add (v e.a x) (v e.b x))
  | some arm => liftPlane true (fun x => add (add (v e.a x) (v e.b x)) (v arm x))

/-- Direct verifier formula, including the separate multiplier for triples. -/
def Entry.eval (e : Entry) (q : Query R) : R :=
  let v := strided q e.count
  let row := eqTab q.rule e.rule
  let pair := eqTab q.pair e.pair
  match e.c with
  | none => mul (mul row pair) (add (v e.a) (v e.b))
  | some arm => mul (mul (mul q.beta row) pair) (add (add (v e.a) (v e.b)) (v arm))

theorem entry_mle (e : Entry) (q : Query R) (h : e.Valid q.shape) :
    mle (e.incidence q.shape) q.point = e.eval q := by
  obtain ⟨hp, hr, hn, ha, hb, hc⟩ := h
  unfold Entry.incidence Query.point Entry.eval
  dsimp only
  cases ec : e.c with
  | none =>
    rw [plane_mle, mle_add, column_mle q _ _ _ _ hp hr hn ha,
      column_mle q _ _ _ _ hp hr hn hb, ← left_distrib]
    rfl
  | some arm =>
    rw [plane_mle, mle_add, mle_add, column_mle q _ _ _ _ hp hr hn ha,
      column_mle q _ _ _ _ hp hr hn hb, column_mle q _ _ _ _ hp hr hn (hc arm ec),
      ← left_distrib, ← left_distrib]
    simp only [↓reduceIte, mul_assoc]

def incidence (s : Shape) : List Entry → Nat → R
  | [] => fun _ => zero
  | e :: es => fun x => add (e.incidence s x) (incidence s es x)

def evaluate (q : Query R) : List Entry → R
  | [] => zero
  | e :: es => add (e.eval q) (evaluate q es)

theorem links_mle (q : Query R) (es : List Entry) (h : ∀ e ∈ es, e.Valid q.shape) :
    mle (incidence q.shape es) q.point = evaluate q es := by
  induction es with
  | nil => exact mle_const zero _
  | cons e es ih =>
    rw [incidence, mle_add, entry_mle e q (h _ (.head _)), ih (fun x hx => h _ (.tail _ hx))]
    rfl

def matrix (s : Shape) (es : List Entry) (bs : List Bool) : R :=
  incidence s es (bitIndex bs)

/-- A direct static link response is exactly one claim on a matrix
    determined entirely by the registered shape and wiring. -/
theorem claim_iff (q : Query R) (es : List Entry) (h : ∀ e ∈ es, e.Valid q.shape) (v : R) :
    PublicMatrixClaim.Holds (matrix q.shape es) (q.point, v) ↔ evaluate q es = v := by
  change Dsig.Category.mle q.point (fun bs => incidence q.shape es (bitIndex bs)) = v ↔ _
  rw [packed, links_mle q es h]

theorem checked_claim_iff (q : Query R) (es : List Entry)
    (checked : es.all (fun e => e.checkShape q.shape) = true) (v : R) :
    PublicMatrixClaim.Holds (matrix q.shape es) (q.point, v) ↔ evaluate q es = v :=
  claim_iff q es (fun e he => Entry.valid_of_checkShape (List.all_eq_true.mp checked e he)) v

#assert_std_axioms packed column_mle plane_mle links_mle claim_iff

/-- A whole block of low coordinates factors out without any division in R. -/
private theorem split_eq (lo hi : List R) (x y : Nat) (hx : x < 2^lo.length) :
    eqTab (lo ++ hi) (x + 2^lo.length * y) = mul (eqTab lo x) (eqTab hi y) := by
  induction lo generalizing x with
  | nil =>
    simp only [List.length_nil, Nat.pow_zero] at hx
    rw [show x = 0 by omega]
    simp only [List.nil_append,List.length_nil,Nat.pow_zero,Nat.one_mul,Nat.zero_add,eqTab,one_mul]
  | cons a as ih =>
    simp only [List.length_cons, Nat.pow_succ] at hx ⊢
    have he : 2^as.length * 2 * y = 2 * (2^as.length * y) := by
      rw [Nat.mul_comm (2^as.length), Nat.mul_assoc]
    rw [he]
    simp only [List.cons_append, eqTab]
    rw [show (x + 2 * (2^as.length * y)) % 2 = x % 2 by omega,
      show (x + 2 * (2^as.length * y)) / 2 = x / 2 + 2^as.length * y by omega,
      ih (x/2) (by omega), mul_assoc]

/-- `eval_strided_word_sum` peels off the low log-stride bits. The
    remaining sum is over an ordinary shifted interval, including the
    empty and singleton cases. -/
theorem strided_split (q : Query R) (n : Nat) (a : Arm)
    (lo hi : List R) (parts : q.word = lo ++ hi) (stride : a.logStride = lo.length) :
    strided q n a = mul (eqTab lo (a.base % 2^a.logStride))
      (sumTo (fun l => mul (eqTab q.lane l) (eqTab hi (a.base / 2^a.logStride + l))) n) := by
  unfold strided Arm.addr
  rw [parts, stride, ← sumTo_mul_left]
  apply sumTo_congr
  intro l _
  have addr : a.base + 2^lo.length * l =
      a.base % 2^lo.length + 2^lo.length * (a.base / 2^lo.length + l) := by
    rw [Nat.mul_add, ← Nat.add_assoc, Nat.mod_add_div]
  rw [addr, split_eq _ _ _ _ (Nat.mod_lt _ (Nat.two_pow_pos _)),
      ← mul_assoc, mul_comm (eqTab q.lane l), mul_assoc]

/-- Drop a contiguous block and pack the remaining low and high parts
    together, as in `sparse_fold.rs::contract`. -/
def outside (start width x : Nat) :=
  x % 2^start + 2^start * (x / 2^(start+width))

def inside (start width x : Nat) := (x / 2^start) % 2^width

theorem contract_index (lo block hi : List R) (x : Nat) :
    eqTab (lo ++ (block ++ hi)) x =
      mul (eqTab (lo ++ hi) (outside lo.length block.length x))
          (eqTab block (inside lo.length block.length x)) := by
  have split (l h : List R) (i : Nat) :
      eqTab (l ++ h) i = mul (eqTab l (i % 2^l.length)) (eqTab h (i / 2^l.length)) := by
    simpa only [Nat.mod_add_div] using split_eq l h (i % 2^l.length) (i / 2^l.length)
      (Nat.mod_lt _ (Nat.two_pow_pos _))
  unfold outside inside
  rw [split, split block, split_eq lo hi _ _ (Nat.mod_lt _ (Nat.two_pow_pos _)),
      Nat.div_div_eq_div_mul, ← Nat.pow_add, mul_assoc, mul_comm (eqTab block _)]

/-- Sparse supports are lists rather than sets. Equal indices add once
    per occurrence, and in characteristic two even multiplicities vanish. -/
def sparse : List Nat → Nat → R
  | [] => fun _ => zero
  | i :: xs => fun x => add (spike i x) (sparse xs x)

def contract (lo hi : List R) (width : Nat) : List Nat → Nat → R
  | [] => fun _ => zero
  | i :: xs => fun x =>
    add (mul (eqTab (lo ++ hi) (outside lo.length width i))
        (spike (inside lo.length width i) x)) (contract lo hi width xs x)

/-- Evaluating the contracted block gives the full sparse MLE, for
    arbitrary preceding challenges and fixed suffix coordinates. -/
theorem contract_mle (lo block hi : List R) (support : List Nat)
    (valid : ∀ x ∈ support, x < 2^(lo ++ (block ++ hi)).length) :
    mle (contract lo hi block.length support) block =
      mle (sparse support) (lo ++ (block ++ hi)) := by
  induction support with
  | nil => rw [contract, sparse, mle_const, mle_const]
  | cons x xs ih =>
    rw [contract, sparse, mle_add, mle_add, mle_scale, at_addr block (inside lo.length block.length x) (by unfold inside; exact Nat.mod_lt _ (Nat.two_pow_pos _)),
      at_addr _ x (valid _ (.head _)), contract_index, ih (fun i h => valid i (.tail _ h))]

/-- Pairing the two low selector values removes that coordinate from the
    equality weight, even when the challenge is zero or one. -/
theorem pair_contract (b : R) (q : List R) (i : Nat) :
    add (eqTab (b :: q) (2*i)) (eqTab (b :: q) (2*i+1)) = eqTab q i := by
  simp only [eqTab, show (2*i)%2 ≠ 1 by omega, show (2*i+1)%2 = 1 by omega,
    show (2*i)/2 = i by omega, show (2*i+1)/2 = i by omega, ↓reduceIte]
  rw [← right_distrib, sub_add_cancel, one_mul]

open Dsig.BinField PanZk.Zkvm.BinExtVole

theorem double_is_zero (x : Nat) (u : List Nat) :
    sparse (R := BinExt320) (x :: x :: u) = sparse u := by
  funext j
  simp only [sparse, ← add_assoc, binExt_add_self, zero_add]

theorem alias_copy (q : Query BinExt320) (p r n : Nat) (a : Arm) :
    Entry.eval ⟨p,r,n,a,a,none⟩ q = zero := by
  simp only [Entry.eval, binExt_add_self, LawfulCommRing.mul_zero]

#assert_std_axioms strided_split contract_index contract_mle pair_contract double_is_zero alias_copy

/-- Natural-number version of the shift-and-OR expression in
    `Links::support`. The low bit is still zero. -/
def index (s : Shape) (word row lane pair : Nat) : Nat :=
  ((((((word <<< s.rule) ||| row) <<< s.lane) ||| lane) <<< s.pair) ||| pair) <<< 1

private theorem packed_spike (bits i j : Nat) (h : i < 2^bits) :
    atIndex (R := R) bits i (spike j) = spike ((j <<< bits) ||| i) := by
  rw [← Nat.shiftLeft_add_eq_or_of_lt h j, Nat.shiftLeft_eq, Nat.mul_comm j, Nat.add_comm _ i]
  funext x
  unfold atIndex spike
  by_cases e : x = i + 2^bits*j
  · subst x
    simp only [mod_low _ _ _ h, div_low _ _ _ h, decide_true, bitVal, ↓reduceIte, one_mul]
  · rw [decide_eq_false e]
    by_cases low : x % 2^bits = i
    · have high : x / 2^bits ≠ j := by
        intro high
        apply e
        rw [← low, ← high, Nat.mod_add_div]
      rw [decide_eq_false high]
      exact LawfulCommRing.mul_zero _
    · rw [decide_eq_false low]
      exact LawfulCommRing.zero_mul _

private theorem paired_spike (i : Nat) :
    liftPlane (R := R) false (spike i) =
      fun x => add (spike (i <<< 1) x) (spike (i <<< 1 + 1) x) := by
  funext x
  change spike i (x / 2) = _
  rw [Nat.shiftLeft_eq, show 2^1 = 2 by rfl]
  unfold spike
  by_cases e : x = i*2
  · rw [decide_eq_true e, decide_eq_false (show x ≠ i*2+1 by omega),
      decide_eq_true (show x / 2 = i by omega)]
    exact (add_zero _).symm
  · rw [decide_eq_false e]
    have h : (x / 2 = i) = (x = i*2+1) := propext (by omega)
    simp only [h]
    exact (zero_add _).symm

/-- Pointwise address identity for one source, destination or XOR tap.
    The emissions are exactly `[at, at+1]` or `[at+1]`, without a set
    conversion. Lanes, tuples and rules then add by linearity. -/
theorem support_cell (s : Shape) (w r l p : Nat) (triple : Bool)
    (hr : r < 2^s.rule) (hl : l < 2^s.lane) (hp : p < 2^s.pair) :
    liftPlane (R := R) triple
      (atIndex s.pair p (atIndex s.lane l (atIndex s.rule r (spike w)))) =
      sparse (if triple then [index s w r l p + 1]
              else [index s w r l p, index s w r l p + 1]) := by
  rw [packed_spike _ _ _ hr, packed_spike _ _ _ hl, packed_spike _ _ _ hp]
  unfold index
  cases triple
  · simp only [paired_spike, Bool.false_eq_true, ↓reduceIte, sparse, add_zero]
  · funext x
    simp only [liftPlane, ↓reduceIte, sparse, add_zero]
    rw [packed_spike 1 1 _ (by decide), ← Nat.shiftLeft_add_eq_or_of_lt (show 1 < 2^1 by decide)]

#assert_std_axioms support_cell

private theorem join_bound {a b i j : Nat} (ha : a < 2^i) (hb : b < 2^j) :
    (a <<< j ||| b) < 2^(i+j) := by
  rw [← Nat.shiftLeft_add_eq_or_of_lt hb a, Nat.shiftLeft_eq, Nat.pow_add]
  have h := Nat.mul_le_mul_right (2^j) ha
  rw [Nat.succ_mul] at h
  omega

/-- Both low-bit choices fit the registered width, so the bound of
    63 variables in the sparse prover also suffices at the selector. -/
theorem support_bound (s : Shape) (w r l p : Nat)
    (hw : w < 2^s.word) (hr : r < 2^s.rule)
    (hl : l < 2^s.lane) (hp : p < 2^s.pair) :
    index s w r l p + 1 < 2^(1 + s.pair + s.lane + s.rule + s.word) := by
  have one : 1 < 2^1 := by decide
  have h := join_bound (join_bound (join_bound (join_bound hw hr) hl) hp) one
  rw [← Nat.shiftLeft_add_eq_or_of_lt one,
      show s.word + s.rule + s.lane + s.pair + 1 =
           1 + s.pair + s.lane + s.rule + s.word by omega] at h
  exact h

#assert_std_axioms support_bound
end PanZk.Zkvm.LinkMatrix

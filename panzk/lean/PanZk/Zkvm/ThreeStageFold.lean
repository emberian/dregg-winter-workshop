import Dsig.Spine.BinPcsVerify
import Dsig.Tactics.StdAxioms

/-! Shared affine weights and cross-fiber selectors for the [6,4,4] and [6,3,3] openings.
    Compare `transition/wrap/fold_arith.rs` and `selector.rs`.
    The leftmost coordinates and fiber symbols here are the inputs of those
    gadgets. The coordinate recurrence on the registered coset is proved
    (`law_on_coset`, `leftmost_on_coset`); the links of these inputs to the
    authenticated paths are a separate obligation. -/
namespace PanZk.Zkvm.ThreeStageFold
set_option autoImplicit false

open Dsig.BinField Dsig.Piop CommRingOps LawfulCommRing
open Dsig.Spine.BinPcsVerify Dsig.Crypto.RingSwitchSubfield

private theorem cancelG (x : GF2_64) : add x x = zero := GF2_64.ext (Nat.xor_self _)

private theorem lift_add (a b : GF2_64) : (ofLimb0 (add a b) : E) = add (ofLimb0 a) (ofLimb0 b) := by
  apply K.ext
  show [add a b, zero, zero, zero, zero] =
    [add a b, add zero zero, add zero zero, add zero zero, add zero zero]
  rw [add_zero]

private theorem scale_eq (b : E) (g : GF2_64) : mulG b g = mul b (ofLimb0 g) := by
  have hc : ofLimb0 g = red mExt (Pol.C g) := by
    apply K.ext
    change [g, zero, zero, zero, zero] = addHead g (mulXmod extLow (List.replicate 5 zero))
    rw [show mulXmod extLow (List.replicate 5 (zero : GF2_64)) = List.replicate 5 zero by decide]
    show _ = [add g zero, zero, zero, zero, zero]
    rw [add_zero]
  rw [mul_comm, hc]
  apply K.ext
  rw [K.C_mul]
  change b.1.map (fun c => mul c g) = psmul g b.1
  induction b.1 with
  | nil => rfl
  | cons c cs ih =>
    rw [List.map_cons, mul_comm c g, ih]
    rfl

private def mix (v : List (GF2_64 × Nat)) (j : Nat) (a : GF2_64) :=
  v.foldl (fun acc (t, i) => if j.testBit i then add acc t else acc) a

private theorem mix_xor (v : List (GF2_64 × Nat)) (j k : Nat) (a b : GF2_64) :
    mix v (j ^^^ k) (add a b) = add (mix v j a) (mix v k b) := by
  induction v generalizing a b with
  | nil => rfl
  | cons p v ih =>
    rcases p with ⟨t,i⟩
    change mix v (j ^^^ k) (if (j ^^^ k).testBit i then add (add a b) t else add a b) =
      add (mix v j (if j.testBit i then add a t else a)) (mix v k (if k.testBit i then add b t else b))
    rw [Nat.testBit_xor]
    cases j.testBit i <;> cases k.testBit i <;> simp only [Bool.false_xor, Bool.true_xor,
      Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte] <;> rw [← ih]
    · rw [add_assoc]
    · rw [add_assoc, add_comm b t, ← add_assoc]
    · rw [add_add_add_comm, cancelG, add_zero]

def delta (tw : Subspaces) (s i : Nat) :=
  add (twiddle tw s i) (twiddle tw s 0)

theorem twiddle_xor (tw : Subspaces) (s j k : Nat) :
    twiddle tw s (j ^^^ k) = add (twiddle tw s j) (delta tw s k) := by
  unfold delta twiddle
  generalize tw.getD s (zero, []) = p
  rcases p with ⟨o,v⟩
  change mix v.zipIdx (j ^^^ k) o = add (mix v.zipIdx j o) (add (mix v.zipIdx k o) (mix v.zipIdx 0 o))
  rw [← mix_xor, Nat.xor_zero, cancelG, ← mix_xor, add_zero]

private theorem lowbits (u n : Nat) :
    u % 2^(n+1) = u % 2^n ^^^ (if u.testBit n then 2^n else 0) := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases he : n = i
  · subst i
    cases e : u.testBit n <;> simp [e, Nat.testBit_mod_two_pow]
  · have h : (i < n+1) = (i < n) := propext (by omega)
    cases e : u.testBit n <;> simp [h, he, Nat.testBit_mod_two_pow]

/-- One row per basis direction shared across draws. -/
def taps (p : Nat → E) (u : Nat) : Nat → E
  | 0 => zero
  | n+1 => add (taps p u n) (if u.testBit n then p n else zero)

theorem taps_eq (tw : Subspaces) (s : Nat) (b : E) (p : Nat → E)
    (n u : Nat) (hp : ∀ i, i < n → p i = mul b (ofLimb0 (delta tw s (2^i)))) :
    taps p u n = mul b (ofLimb0 (delta tw s (u % 2^n))) := by
  induction n with
  | zero =>
    simp only [taps, Nat.pow_zero, Nat.mod_one, delta, cancelG]
    rw [show ofLimb0 zero = zero by rfl, mul_zero]
  | succ n ih =>
    rw [taps, ih (fun i h => hp i (by omega)), lowbits]
    cases e : u.testBit n
    · simp
      rw [add_zero]
    · simp only [↓reduceIte, hp n (by omega), ← left_distrib, ← lift_add]
      unfold delta
      rw [twiddle_xor, add_assoc (twiddle tw s _) (twiddle tw s 0), add_comm (twiddle tw s 0)]
      rw [← add_assoc]
      rfl

private theorem disjoint (q bits u : Nat) (h : u < 2^bits) :
    (q <<< bits) + u = (q <<< bits) ^^^ u := by
  rw [Nat.shiftLeft_eq, Nat.mul_comm]
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_two_pow_mul_add q h, Nat.testBit_xor, Nat.testBit_two_pow_mul]
  by_cases l : i < bits
  · simp [l, Nat.not_le.mpr l]
  · have hb : u < 2^i := Nat.lt_of_lt_of_le h (Nat.pow_le_pow_right (by decide) (by omega))
    simp [l,Nat.le_of_not_lt l,Nat.testBit_lt_two_pow hb]

private theorem point_split (tw : Subspaces) (s q bits u : Nat) (h : u < 2^bits) :
    point tw s ((q <<< bits) + u) =
    add (add (point tw s (q <<< bits)) (GF2_64.ofNat (u % 2))) (delta tw s (u/2)) := by
  have ne : GF2_64.ofNat (((q <<< bits) + u) % 2) =
      add (GF2_64.ofNat ((q <<< bits)%2)) (GF2_64.ofNat (u%2)) := by
    cases bits with
    | zero =>
      have : u = 0 := by simp only [Nat.pow_zero] at h; omega
      subst u
      exact (add_zero _).symm
    | succ k =>
      have e : (q <<< (k+1))%2 = 0 := by
        rw [Nat.shiftLeft_eq,Nat.pow_succ,← Nat.mul_assoc]; omega
      rw [show ((q <<< (k+1)) + u) % 2 = u % 2 by omega, e]
      exact (zero_add _).symm
  unfold point
  rw [ne,disjoint q bits u h,Nat.xor_div_two,twiddle_xor,← add_assoc]
  rw [add_assoc (GF2_64.ofNat _) (GF2_64.ofNat _),add_comm (GF2_64.ofNat (u%2)),← add_assoc]

/-- One multiplication by the base y per draw and step, one per basis
    direction shared by all draws, and only additions within each fiber. -/
def fastPair (tw : Subspaces) (s bits u : Nat) (a b : E) (x : GF2_64)
    (byBase : E) (p : Nat → E) (lo hi : E) : E :=
  let dy := add (if u.testBit 0 then b else zero) (taps p (u/2) (bits-1))
  let factor := add (add (ofLimb0 (add x (delta tw s u))) a) (add byBase dy)
  add lo (mul factor (add lo hi))

theorem pair_correct (tw : Subspaces) (s bits q u : Nat) (a b : E) (base : E)
    (p : Nat → E) (lo hi : E) (hu : u < 2^bits)
    (hb : base = mul b (ofLimb0 (point tw (s+1) (q <<< bits))))
    (hp : ∀ i, i < bits-1 → p i = mul b (ofLimb0 (delta tw (s+1) (2^i)))) :
    fastPair tw s bits u a b (twiddle tw s (q <<< bits)) base p lo hi =
      foldPair lo hi (twiddle tw s ((q <<< bits) + u))
        (point tw (s+1) ((q <<< bits) + u)) a b := by
  have half : u / 2 < 2 ^ (bits - 1) := by
    cases bits with
    | zero => simp only [Nat.pow_zero] at hu; simp; omega
    | succ k => rw [Nat.pow_succ] at hu; simp; omega
  have bit : mul b (ofLimb0 (GF2_64.ofNat (u % 2))) = if u.testBit 0 then b else zero := by
    rcases (show u%2=0 ∨ u%2=1 by omega) with h|h
    · rw [ite_eq_right (by rw [← Nat.mod_two_eq_one_iff_testBit_zero]; omega),h]
      exact mul_zero _
    · rw [ite_eq_left (Nat.mod_two_eq_one_iff_testBit_zero.mp h),h]
      exact mul_one _
  unfold fastPair foldPair
  rw [point_split tw _ q bits u hu,disjoint q bits u hu,twiddle_xor,
      scale_eq, lift_add (add _ _) _,lift_add (point _ _ _) _,
      left_distrib b (add _ _) _,left_distrib b (ofLimb0 (point _ _ _)) _,bit,
      taps_eq tw (s+1) b p (bits-1) (u/2) hp,Nat.mod_eq_of_lt half,hb,
      add_assoc (mul b (ofLimb0 (point _ _ _)))]

/-- A row witness for one stage. Stage zero has 64 symbols and the next
    two have 16 or 8 each. The lane number u is local to one reduction level.
    Only the leftmost pair coordinates are inputs from the twiddle gadget. -/
structure Rows (tw : Subspaces) (fc : Array (E × E)) (q k step : Nat)
    (fiber : List E) (v : Nat → Nat → E) (base : Nat → E) (p : Nat → Nat → E) : Prop where
  shape : fiber.length = 2^k
  input : ∀ u, u < 2^k → v 0 u = fiber.toArray.getD u zero
  baseMul : ∀ l, l < k → base l =
    mul (fc.getD (step+l) (zero,zero)).2
      (ofLimb0 (point tw (step+l+1) (q <<< (k-1-l))))
  shared : ∀ l, l < k → ∀ i, i < (k-1-l)-1 →
    p l i = mul (fc.getD (step+l) (zero,zero)).2 (ofLimb0 (delta tw (step+l+1) (2^i)))
  row : ∀ l, l < k → ∀ u, u < 2^(k-1-l) →
    v (l+1) u = fastPair tw (step+l) (k-1-l) u
      (fc.getD (step+l) (zero,zero)).1 (fc.getD (step+l) (zero,zero)).2
      (twiddle tw (step+l) (q <<< (k-1-l))) (base l) (p l) (v l (2*u)) (v l (2*u+1))

private theorem range_getD (n : Nat) (f : Nat → E) (i : Nat) (hi : i < n) :
    ((List.range n).toArray.map f).getD i zero = f i := by
  simp [Array.getD,hi]

/-- Relate *any* satisfying assignments to the existing native verifier's
    `foldFiber` recurrence, rather than identifying the witness with a fill. -/
theorem Rows.correct {tw : Subspaces} {fc : Array (E × E)} {q k step : Nat}
    {fiber : List E} {v : Nat → Nat → E} {base : Nat → E} {p : Nat → Nat → E}
    (h : Rows tw fc q k step fiber v base p) :
    v k 0 = foldFiber tw fc q k step fiber := by
  suffices ∀ n l, n + l = k → ∀ cur : Array E, cur.size = 2^n →
      (∀ u, u < 2^n → v l u = cur.getD u zero) →
      v k 0 = (foldFiberGo tw fc q k step n l cur).getD 0 zero by
    exact this k 0 rfl _ (by simp [h.shape]) h.input
  intro n
  induction n with
  | zero =>
    intro l e cur _ hv
    rw [Nat.zero_add] at e
    subst l
    exact hv 0 (by decide)
  | succ n ih =>
    intro l e cur hcur hv
    have hs : cur.size / 2 = 2^n := by rw [hcur,Nat.pow_succ]; omega
    have hl : l < k := by omega
    have bits : k - 1 - l = n := by omega
    rw [foldFiberGo]
    apply ih (l+1) (by omega)
    · simp [hs]
    intro u hu
    have hu' : u < 2^(k-1-l) := by simpa only [bits] using hu
    rw [h.row l hl u hu', pair_correct _ _ _ _ _ _ _ _ _ _ _ hu' (h.baseMul l hl) (h.shared l hl)]
    have a := hv (2*u) (by rw [Nat.pow_succ]; omega)
    have b := hv (2*u+1) (by rw [Nat.pow_succ]; omega)
    rw [a,b]
    rw [range_getD _ _ _ (by omega)]
    rfl

/-- The multiplexer equations consume d low bits, least first.
    Each layer reads a pair, with the last result also the prior fold. -/
def Selector (d q : Nat) (w : Nat → Nat → E) : Prop :=
  ∀ l, l < d → ∀ i, i < 2^(d-1-l) →
    mul (if q.testBit l then one else zero) (add (w l (2*i)) (w l (2*i+1))) =
      add (w l (2*i)) (w (l+1) i)

private theorem choose (x y z : E) (b : Bool)
    (h : mul (if b then one else zero) (add x y) = add x z) :
    z = if b then y else x := by
  apply add_left_cancel (a := x)
  rw [← h]
  cases b
  · exact (zero_mul _).trans (add_self _).symm
  · exact one_mul _

theorem selector_correct {d q : Nat} {w : Nat → Nat → E} (h : Selector d q w) :
    w d 0 = w 0 (q%2^d) := by
  induction d generalizing q w with
  | zero => rw [Nat.pow_zero, Nat.mod_one]
  | succ d ih =>
    have tail : Selector d (q/2) (fun l => w (l+1)) := by
      intro l hl i hi
      rw [Nat.testBit_div_two]
      exact h (l+1) (by omega) i (by simpa only [show d+1-1-(l+1) = d-1-l by omega] using hi)
    let i := q/2%2^d
    have hi : i < 2^(d+1-1-0) := Nat.mod_lt _ (Nat.two_pow_pos d)
    have step : w 1 i = w 0 (2*i + q%2) := by
      rw [choose _ _ _ _ (h 0 (by omega) i hi),Nat.testBit_eq_decide_div_mod_eq]
      split <;> rename_i e <;> simp at e <;> congr 1 <;> omega
    have endEq : w (d+1) 0 = w 1 i := ih tail
    rw [endEq,step,Nat.pow_succ, Nat.mul_comm (2^d) 2,
        Nat.mod_mul (x:=q) (a:=2) (b:=2^d), Nat.add_comm (q%2)]

/-- At a seam the final y is the point at q. The next x is at the
    beginning of the fiber indexed by q / 2^(bits+1). Their delta
    uses the same low bits as the selector, with bits = 3 or 2. -/
theorem coordinate_seam (tw : Subspaces) (s q bits : Nat) :
    point tw s q =
      add (add (twiddle tw s ((q/2^(bits+1)) <<< bits)) (GF2_64.ofNat (q%2)))
        (delta tw s ((q%2^(bits+1))/2)) := by
  let n := q/2^(bits+1)
  have h := point_split tw s n (bits+1) (q%2^(bits+1)) (Nat.mod_lt _ (Nat.two_pow_pos _))
  have i : (n <<< (bits+1)) + q%2^(bits+1) = q := by
    rw [Nat.shiftLeft_eq]
    exact Nat.div_add_mod' _ _
  have x : point tw s (n <<< (bits+1)) = twiddle tw s (n <<< bits) := by
    unfold point
    rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq, Nat.pow_succ, ← Nat.mul_assoc,
        Nat.mul_mod_left, Nat.mul_div_cancel _ (by decide : 0 < 2)]
    exact zero_add _
  rw [i,x,show q%2^(bits+1)%2 = q%2 by rw [Nat.pow_succ,Nat.mod_mul_left_mod]] at h
  exact h

def advance (inv : Nat → GF2_64) (s : Nat) (x : GF2_64) : GF2_64 :=
  mul (add (mul x x) x) (inv (s+1))

/-- A row-wise subspace recurrence suffices to derive all leftmost x
    coordinates and the terminal y from a single leftmost x input. The
    hypothesis `law` concerns the registered coset, independently of the
    draw; `law_on_coset` proves it there and `leftmost_on_coset` is this
    theorem with it discharged. -/
theorem leftmost {tw : Subspaces} {inv : Nat → GF2_64}
    (dim q step k : Nat) (hk : 0 < k) (endBound : step+k ≤ dim)
    (hq : q < 2^(dim-(step+k)))
    (law : ∀ s, step ≤ s → s < step+k → ∀ j, j < 2^(dim-1-s) →
      advance inv s (twiddle tw s j) = point tw (s+1) j)
    (x : Nat → GF2_64)
    (first : x 0 = twiddle tw step (q <<< (k-1)))
    (grow : ∀ l, l < k → x (l+1) = advance inv (step+l) (x l)) :
    (∀ l, l < k → x l = twiddle tw (step+l) (q <<< (k-1-l))) ∧
    x k = point tw (step+k) q := by
  have next (l : Nat) (hl : l < k) :
      advance inv (step+l) (twiddle tw (step+l) (q <<< (k-1-l))) =
        point tw (step+l+1) (q <<< (k-1-l)) := by
    apply law (step+l) (by omega) (by omega)
    rw [Nat.shiftLeft_eq, show dim-1-(step+l) = (dim-(step+k)) + (k-1-l) by omega, Nat.pow_add]
    exact Nat.mul_lt_mul_of_pos_right hq (Nat.two_pow_pos _)
  have all (l : Nat) (hl : l < k) : x l = twiddle tw (step+l) (q <<< (k-1-l)) := by
    induction l with
    | zero => exact first
    | succ l ih =>
      rw [grow l (by omega),ih (by omega),next l (by omega),point]
      have e : q <<< (k-1-l) = (q <<< (k-1-(l+1))) * 2 := by
        rw [Nat.shiftLeft_eq,Nat.shiftLeft_eq,show k-1-l = k-1-(l+1)+1 by omega,
            Nat.pow_succ, Nat.mul_assoc]
      rw [e, Nat.mul_mod_left, Nat.mul_div_cancel _ (by decide : 0 < 2)]
      exact zero_add _
  refine ⟨all, ?_⟩
  have last := grow (k-1) (by omega)
  rw [all (k-1) (by omega), next (k-1) (by omega), Nat.sub_self, Nat.shiftLeft_zero,
      Nat.add_assoc, Nat.sub_add_cancel hk] at last
  exact last

/-! ### `law` on the registered coset

`twBasesOnCoset` and the Rust `subspace_g0_invs` iterate the same `basisStep`. Since
`x ↦ x² + x` is additive in characteristic two, it maps the twiddle sum at step `s` to the
unnormalized sum at step `s + 1`, and dividing by that step's head gives `point` there. -/

/-- One step of `twBasesGo` and of `subspace_g0_invs` (`gadgets.rs`): divide by the head, drop
    it, and apply `x ↦ x² + x`. -/
def basisStep (basis : List GF2_64) : List GF2_64 :=
  (basis.tail.map fun b => mul b (GF2_64.inv (basis.headD zero))).map fun w => add (mul w w) w

/-- `basisStep` applied `s` times. -/
def basisIter : Nat → List GF2_64 → List GF2_64
  | 0, basis => basis
  | s + 1, basis => basisIter s (basisStep basis)

/-- The basis at step `s` of the coset of dimension `d`. -/
def basisAt (d s : Nat) : List GF2_64 := basisIter s ((List.range d).map xPow)

/-- `subspace_g0_invs(d, _)[s]`: the inverse of the head of the basis at step `s`, the `inv` the
    twiddle gadget (`wrap/twiddle.rs`) scales by. -/
def g0Inv (d s : Nat) : GF2_64 := GF2_64.inv ((basisAt d s).headD zero)

/-- The heads of the first `n` bases from `basis` on are all nonzero. -/
def headsOk : Nat → List GF2_64 → Bool
  | 0, _ => true
  | n + 1, basis => decide (basis.headD zero ≠ zero) && headsOk n (basisStep basis)

/-- The offset plus the elements of `ts` selected by the low bits of `j`: `twiddle` unrolled. -/
def bitSum : GF2_64 → List GF2_64 → Nat → GF2_64
  | o, [], _ => o
  | o, t :: ts, j => bitSum (if j % 2 = 1 then add o t else o) ts (j / 2)

private theorem foldl_bitSum (j : Nat) : ∀ (ts : List GF2_64) (k : Nat) (o : GF2_64),
    (ts.zipIdx k).foldl (fun acc (t, i) => if j.testBit i then add acc t else acc) o =
      bitSum o ts (j / 2 ^ k)
  | [], _, _ => rfl
  | t :: ts, k, o => by
    rw [List.zipIdx_cons, List.foldl_cons, foldl_bitSum j ts (k+1), bitSum]
    dsimp only
    rw [Nat.testBit_eq_decide_div_mod_eq, Nat.pow_succ, ← Nat.div_div_eq_div_mul]
    simp only [decide_eq_true_eq]

private theorem getD_toArray {α : Type} (l : List α) (i : Nat) (d : α) :
    l.toArray.getD i d = l.getD i d := by
  simp [Array.getD_eq_getD_getElem?, List.getD]

private theorem twiddle_eq {l : List (GF2_64 × List GF2_64)} {s : Nat} {o : GF2_64}
    {tw : List GF2_64} (h : l.getD s (zero, []) = (o, tw)) (j : Nat) :
    twiddle l.toArray s j = bitSum o tw j := by
  unfold twiddle
  rw [getD_toArray, h]
  exact (foldl_bitSum j tw 0 o).trans (by rw [Nat.pow_zero, Nat.div_one])

private def frob (x : GF2_64) : GF2_64 := add (mul x x) x

private theorem frob_add (a b : GF2_64) : frob (add a b) = add (frob a) (frob b) := by
  unfold frob
  rw [right_distrib, left_distrib, left_distrib, mul_comm b a]
  apply GF2_64.ext
  simp only [GF2_64.add_val]
  generalize (mul a a).val = A
  generalize (mul a b).val = C
  generalize (mul b b).val = B
  generalize a.val = x
  generalize b.val = y
  simp only [Nat.xor_assoc]
  rw [← Nat.xor_assoc C C, Nat.xor_self, Nat.zero_xor, ← Nat.xor_assoc B x y, Nat.xor_comm B x, Nat.xor_assoc x B y]


private theorem bitSum_add (c : GF2_64) : ∀ (ts : List GF2_64) (o : GF2_64) (j : Nat),
    bitSum (add o c) ts j = add (bitSum o ts j) c
  | [], _, _ => rfl
  | t :: ts, o, j => by
    simp only [bitSum]
    split
    · rw [add_assoc, add_comm c t, ← add_assoc]
      exact bitSum_add c ts _ _
    · exact bitSum_add c ts _ _

private theorem bitSum_frob : ∀ (ts : List GF2_64) (o : GF2_64) (j : Nat),
    frob (bitSum o ts j) = bitSum (frob o) (ts.map frob) j
  | [], _, _ => rfl
  | t :: ts, o, j => by
    simp only [bitSum, List.map_cons]
    split
    · rw [bitSum_frob ts, frob_add]
    · rw [bitSum_frob ts]

private theorem bitSum_mul (g : GF2_64) : ∀ (ts : List GF2_64) (o : GF2_64) (j : Nat),
    mul (bitSum o ts j) g = bitSum (mul o g) (ts.map fun t => mul t g) j
  | [], _, _ => rfl
  | t :: ts, o, j => by
    simp only [bitSum, List.map_cons]
    split
    · rw [bitSum_mul g ts, right_distrib]
    · rw [bitSum_mul g ts]

private theorem point_eq {l : List (GF2_64 × List GF2_64)} {s : Nat} {o : GF2_64}
    {tw : List GF2_64} (h : l.getD s (zero, []) = (o, tw)) (j : Nat) :
    point l.toArray s j = add (GF2_64.ofNat (j % 2)) (bitSum o tw (j / 2)) := by
  unfold point
  rw [twiddle_eq h]

private theorem twiddle_cons (a : GF2_64 × List GF2_64) (l : List (GF2_64 × List GF2_64))
    (s j : Nat) : twiddle (a :: l).toArray (s + 1) j = twiddle l.toArray s j := by
  unfold twiddle
  rw [getD_toArray, getD_toArray]
  rfl

private theorem point_cons (a : GF2_64 × List GF2_64) (l : List (GF2_64 × List GF2_64))
    (s j : Nat) : point (a :: l).toArray (s + 1) j = point l.toArray s j := by
  unfold point
  rw [twiddle_cons]

private theorem ofNat_bit (j : Nat) :
    GF2_64.ofNat (j % 2) = if j % 2 = 1 then one else zero := by
  rcases Nat.mod_two_eq_zero_or_one j with h | h <;> rw [h] <;> exact GF2_64.ext (by decide)

private theorem normalize_step (c : GF2_64) (next : List GF2_64) (nz : next.headD zero ≠ zero)
    (j : Nat) :
    mul (bitSum c next j) (GF2_64.inv (next.headD zero)) =
      add (GF2_64.ofNat (j % 2))
        (bitSum (mul c (GF2_64.inv (next.headD zero)))
          (next.tail.map fun b => mul b (GF2_64.inv (next.headD zero))) (j / 2)) := by
  cases next with
  | nil => exact absurd rfl nz
  | cons b0 rest =>
    simp only [List.headD, List.tail] at nz ⊢
    have inv : mul b0 (GF2_64.inv b0) = one := LawfulField.mul_inv_cancel b0 nz
    rw [bitSum, bitSum_mul, ofNat_bit]
    split
    · rw [right_distrib, inv, bitSum_add, add_comm]
    · rw [zero_add]

private theorem law_go : ∀ (s n : Nat) (basis : List GF2_64) (shift : GF2_64), s + 1 < n →
    (basisIter (s + 1) basis).headD zero ≠ zero → ∀ j,
    mul (frob (twiddle (twBasesGo n basis shift).toArray s j))
        (GF2_64.inv ((basisIter (s + 1) basis).headD zero)) =
      point (twBasesGo n basis shift).toArray (s + 1) j
  | 0, n + 2, basis, shift, _, nz, j => by
    have h0 : (twBasesGo (n + 2) basis shift).getD 0 (zero, []) =
        (mul shift (GF2_64.inv (basis.headD zero)),
          basis.tail.map fun b => mul b (GF2_64.inv (basis.headD zero))) := rfl
    have h1 : (twBasesGo (n + 2) basis shift).getD 1 (zero, []) =
        (mul (frob (mul shift (GF2_64.inv (basis.headD zero))))
            (GF2_64.inv ((basisStep basis).headD zero)),
          (basisStep basis).tail.map fun b => mul b (GF2_64.inv ((basisStep basis).headD zero))) :=
      rfl
    rw [twiddle_eq h0, point_eq h1, bitSum_frob]
    exact normalize_step _ (basisStep basis) nz j
  | s + 1, n + 1, basis, shift, hs, nz, j => by
    have ih := law_go s n (basisStep basis)
      (add (mul (mul shift (GF2_64.inv (basis.headD zero))) (mul shift (GF2_64.inv (basis.headD zero))))
        (mul shift (GF2_64.inv (basis.headD zero)))) (by omega) nz j
    have e : twBasesGo (n + 1) basis shift =
        (mul shift (GF2_64.inv (basis.headD zero)),
          basis.tail.map fun b => mul b (GF2_64.inv (basis.headD zero))) ::
        twBasesGo n (basisStep basis)
          (add (mul (mul shift (basis.headD zero).inv) (mul shift (basis.headD zero).inv))
            (mul shift (basis.headD zero).inv)) := rfl
    rw [e, twiddle_cons, point_cons]
    exact ih


/-- **The subspace recurrence on the registered coset.** On `twBasesOnCoset d steps offset`
    (`Subspaces::on_coset`), with `inv = g0Inv d`, `advance` maps the twiddle at step `s` to the
    point at step `s + 1`, for every index `j`. Hypothesis `nz`: the head of the basis at step
    `s + 1` is nonzero; `headsOk_spec` gives it from an evaluated `headsOk`. -/
theorem law_on_coset (d steps : Nat) (offset : GF2_64) (s : Nat) (hs : s + 1 < steps)
    (nz : (basisAt d (s + 1)).headD zero ≠ zero) (j : Nat) :
    advance (g0Inv d) s (twiddle (twBasesOnCoset d steps offset) s j) =
      point (twBasesOnCoset d steps offset) (s + 1) j :=
  law_go s steps _ offset hs nz j

/-- An evaluated `headsOk n basis = true` gives a nonzero head at each of the first `n` steps. -/
theorem headsOk_spec : ∀ (n : Nat) (basis : List GF2_64), headsOk n basis = true →
    ∀ s, s < n → (basisIter s basis).headD zero ≠ zero
  | 0, _, _, _, hs => absurd hs (Nat.not_lt_zero _)
  | n + 1, basis, h, s, hs => by
    simp only [headsOk, Bool.and_eq_true, decide_eq_true_eq] at h
    cases s with
    | zero => exact h.1
    | succ s => exact headsOk_spec n (basisStep basis) h.2 s (by omega)

/-- `leftmost` on the registered coset, with `law` discharged by `law_on_coset`. Hypothesis
    `heads` is checked by evaluation at the caller's shape; the shapes `wrap/twiddle.rs`
    registers pass it (the `example`s below). -/
theorem leftmost_on_coset (d steps : Nat) (offset : GF2_64)
    (heads : headsOk steps ((List.range d).map xPow) = true)
    (dim q step k : Nat) (hk : 0 < k) (endBound : step+k ≤ dim) (inside : step + k < steps)
    (hq : q < 2^(dim-(step+k))) (x : Nat → GF2_64)
    (first : x 0 = twiddle (twBasesOnCoset d steps offset) step (q <<< (k-1)))
    (grow : ∀ l, l < k → x (l+1) = advance (g0Inv d) (step+l) (x l)) :
    (∀ l, l < k → x l = twiddle (twBasesOnCoset d steps offset) (step+l) (q <<< (k-1-l))) ∧
    x k = point (twBasesOnCoset d steps offset) (step+k) q :=
  leftmost dim q step k hk endBound hq
    (fun s _ hs j _ => law_on_coset d steps offset s (by omega)
      (headsOk_spec steps _ heads (s + 1) (by omega)) j)
    x first grow

/-- The shapes of `wrap/twiddle.rs`: domain 27 with 14 folds, 25 with 12, 24 with 11; each
    registers `steps + 1` bases. -/
example : headsOk 15 ((List.range 27).map xPow) = true := by decide +kernel
example : headsOk 13 ((List.range 25).map xPow) = true := by decide +kernel
example : headsOk 12 ((List.range 24).map xPow) = true := by decide +kernel


/-- One little-endian mux whose last slot aliases the preceding result. -/
def Link (d q : Nat) (w : Nat → Nat → E) (result : E) (input : Nat → E) : Prop :=
  Selector d q w ∧ w d 0 = result ∧ ∀ i, i < 2^d → w 0 i = input i

theorem Link.correct {d q : Nat} {w : Nat → Nat → E} {result : E} {input : Nat → E}
    (h : Link d q w result input) : result = input (q%2^d) := by
  rw [← h.2.1,selector_correct h.1,h.2.2 _ (Nat.mod_lt _ (Nat.two_pow_pos _))]

/-- The next index is the quotient of the current authenticated index
    by the fiber width. These are the shifts used for address routing. -/
theorem route (raw d : Nat) :
    (raw%2^(13+d+d))/2^d = raw/2^d%2^(13+d) ∧
    (raw/2^d%2^(13+d))/2^d = raw/2^(d+d)%2^13 := by
  constructor
  · rw [Nat.pow_add, Nat.mod_mul_left_div_self]
  · rw [Nat.pow_add, Nat.mod_mul_left_div_self, Nat.div_div_eq_div_mul, Nat.pow_add]

/-- The exact chain for a single draw of the [6,d,d] schedule.
    The constraint on each link is only at the selected next symbol.
    Assumptions external to these rows include authentication of the three
    input fibers, the coset coordinates, the challenges and the final table. -/
theorem draw_general (d : Nat) {tw : Subspaces} {fc : Array (E × E)} {raw : Nat}
    {f g h : List E} {u v w m n : Nat → Nat → E} {a b c : Nat → E}
    {pa pb pc : Nat → Nat → E} {code : Nat → E}
    (first : Rows tw fc (raw%2^(13+d+d)) 6 0 f u a pa)
    (second : Rows tw fc (raw/2^d%2^(13+d)) d 6 g v b pb)
    (third : Rows tw fc (raw/2^(d+d)%2^13) d (6+d) h w c pc)
    (l : Link d (raw%2^(13+d+d)) m (u 6 0) (v 0))
    (r : Link d (raw/2^d%2^(13+d)) n (v d 0) (w 0))
    (last : w d 0 = code (raw/2^(d+d)%2^13)) :
    foldFiber tw fc (raw%2^(13+d+d)) 6 0 f = g.toArray.getD (raw%2^d) zero ∧
    foldFiber tw fc (raw/2^d%2^(13+d)) d 6 g = h.toArray.getD (raw/2^d%2^d) zero ∧
    foldFiber tw fc (raw/2^(d+d)%2^13) d (6+d) h = code (raw/2^(d+d)%2^13) := by
  rw [← first.correct, ← second.correct, ← third.correct, l.correct, r.correct,
      show raw%2^(13+d+d)%2^d = raw%2^d by rw [Nat.pow_add,Nat.mod_mul_left_mod],
      show raw/2^d%2^(13+d)%2^d = raw/2^d%2^d by rw [Nat.pow_add,Nat.mod_mul_left_mod]]
  exact ⟨second.input _ (Nat.mod_lt _ (Nat.two_pow_pos _)),
    third.input _ (Nat.mod_lt _ (Nat.two_pow_pos _)), last⟩

/-- The exact chain for a single draw of the 27-dimensional codeword.
    The constraint on each link is only at the selected next symbol.
    Assumptions external to these rows include authentication of the three
    input fibers, the coset coordinates, the challenges and the final table. -/
theorem draw_correct {tw : Subspaces} {fc : Array (E × E)} {raw : Nat}
    {f g h : List E} {u v w m n : Nat → Nat → E} {a b c : Nat → E}
    {pa pb pc : Nat → Nat → E} {code : Nat → E}
    (first : Rows tw fc (raw%2^21) 6 0 f u a pa)
    (second : Rows tw fc (raw/16%2^17) 4 6 g v b pb)
    (third : Rows tw fc (raw/256%2^13) 4 10 h w c pc)
    (l : Link 4 (raw%2^21) m (u 6 0) (v 0))
    (r : Link 4 (raw/16%2^17) n (v 4 0) (w 0))
    (last : w 4 0 = code (raw/256%2^13)) :
    foldFiber tw fc (raw%2^21) 6 0 f = g.toArray.getD (raw%16) zero ∧
    foldFiber tw fc (raw/16%2^17) 4 6 g = h.toArray.getD (raw/16%16) zero ∧
    foldFiber tw fc (raw/256%2^13) 4 10 h = code (raw/256%2^13) := by
  exact draw_general 4 first second third l r last

/-- The compact SFQ1 schedule, with two three-bit selectors. -/
theorem compact_draw_correct {tw : Subspaces} {fc : Array (E × E)} {raw : Nat}
    {f g h : List E} {u v w m n : Nat → Nat → E} {a b c : Nat → E}
    {pa pb pc : Nat → Nat → E} {code : Nat → E}
    (first : Rows tw fc (raw%2^19) 6 0 f u a pa)
    (second : Rows tw fc (raw/8%2^16) 3 6 g v b pb)
    (third : Rows tw fc (raw/64%2^13) 3 9 h w c pc)
    (l : Link 3 (raw%2^19) m (u 6 0) (v 0))
    (r : Link 3 (raw/8%2^16) n (v 3 0) (w 0))
    (last : w 3 0 = code (raw/64%2^13)) :
    foldFiber tw fc (raw%2^19) 6 0 f = g.toArray.getD (raw%8) zero ∧
    foldFiber tw fc (raw/8%2^16) 3 6 g = h.toArray.getD (raw/8%8) zero ∧
    foldFiber tw fc (raw/64%2^13) 3 9 h = code (raw/64%2^13) := by
  exact draw_general 3 first second third l r last

#assert_std_axioms route
#assert_std_axioms coordinate_seam
#assert_std_axioms leftmost
#assert_std_axioms law_on_coset
#assert_std_axioms leftmost_on_coset
#assert_std_axioms draw_correct
#assert_std_axioms compact_draw_correct
end PanZk.Zkvm.ThreeStageFold

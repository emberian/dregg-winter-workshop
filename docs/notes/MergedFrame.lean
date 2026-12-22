import Dsig.Spine.BinPcsPaths
import Dsig.Tactics.StdAxioms

/-! Bounds on the actual honest sibling lists of pruned BinPCS trees.
Depth is measured from the root. Opaque subtrees have no active nodes. -/
namespace MergedFrame

open Dsig.Spine.BinPcsPaths PTree
open Dsig.Spine.BinPcsVerify (MerkleSuite)
open Dsig.Emit.Duplex (Permutation)
set_option autoImplicit false

def active : Nat → PTree → Nat
  | 0, t => if hasLeaf t then 1 else 0
  | d+1, .node l r => active d l + active d r
  | _+1, _ => 0

theorem active_cut (d n : Nat) (t : PTree) :
    active d t = (cut d n t).length := by
  induction d generalizing n t with
  | zero => simp [active,cut]; split <;> simp
  | succ d ih =>
    cases t <;> simp [active,cut, ← ih]

variable {h d : Nat} {t : PTree}

theorem active_leaves (ht : Shaped h t) : active h t = (t.leaves h).length := by
  induction ht with
  | hidden k => cases k <;> simp [active,hasLeaf,leaves]
  | leaf => simp [active,hasLeaf,leaves]
  | node _ _ hl hr => simp [active,leaves,hl,hr]

/-- Every active parent has one or two active children. -/
theorem children (ht : Shaped h t) (hd : d < h) :
    active d t ≤ active (d+1) t ∧ active (d+1) t ≤ 2 * active d t := by
  induction ht generalizing d with
  | hidden => cases d <;> simp [active,hasLeaf]
  | leaf => omega
  | @node k l r hl hr il ir =>
    cases d with
    | zero =>
      cases el : hasLeaf l <;> cases er : hasLeaf r <;>
        simp [active,hasLeaf,el,er]
    | succ d =>
      have e := il (d := d) (by omega)
      have f := ir (d := d) (by omega)
      simp only [active]
      omega

/-- The missing children are precisely the digests emitted at this level. -/
theorem level [Permutation] {ms : MerkleSuite} (tree idx : Nat) (ht : Shaped h t) (hd : d < h) :
    (sibsAt ms tree d h idx t).length + active (d+1) t = 2 * active d t := by
  induction ht generalizing d idx with
  | hidden => cases d <;> simp [active,hasLeaf,sibsAt]
  | leaf => omega
  | @node k l r hl hr il ir =>
    cases d with
    | zero =>
      cases el : hasLeaf l <;> cases er : hasLeaf r <;>
        simp [sibsAt,active,hasLeaf,el,er]
    | succ d =>
      have e := il (2*idx) (d := d) (by omega)
      have f := ir (2*idx+1) (d := d) (by omega)
      simp only [sibsAt, List.length_append, active]
      omega

theorem active_mono (ht : Shaped h t) {a b : Nat} (ab : a ≤ b) (bh : b ≤ h) :
    active a t ≤ active b t := by
  induction b with
  | zero => have : a = 0 := by omega
            subst a; exact Nat.le_refl _
  | succ b ih =>
    by_cases e : a = b+1
    · rw [e]; exact Nat.le_refl _
    exact Nat.le_trans (ih (by omega) (by omega)) (children ht bh).1

theorem width (ht : Shaped h t) (hd : d ≤ h) : active d t ≤ 2^d := by
  induction d with
  | zero => simp [active]; split <;> decide
  | succ d ih =>
    have e := (children ht hd).2
    have f := ih (by omega)
    rw [Nat.pow_succ]
    omega

def area (t : PTree) : Nat → Nat
  | 0 => 0
  | d+1 => area t d + active d t

theorem telescope [Permutation] {ms : MerkleSuite} (tree : Nat) (ht : Shaped h t) (hd : d ≤ h) :
    (honestSibs ms tree h d t).length + active d t = active 0 t + area t d := by
  induction d with
  | zero => simp [honestSibs,area]
  | succ d ih =>
    have e := level (ms := ms) tree 0 ht hd
    have f := ih (by omega)
    rw [honestSibs, List.length_append, area]
    omega

theorem area_top (ht : Shaped h t) (hd : d ≤ h) : active 0 t + area t d ≤ 2^d := by
  induction d with
  | zero => simpa [area] using width ht (Nat.zero_le _)
  | succ d ih =>
    have e := ih (by omega)
    have f := width ht (d := d) (by omega)
    rw [area,Nat.pow_succ]
    omega

/-- Split at *any* depth k. No monotonicity assumption on the maximum
as a function of the number of distinct leaves is needed. -/
theorem sibling_bound [Permutation] {ms : MerkleSuite} (tree k : Nat) (ht : Shaped h t) (hk : k ≤ h) :
    (honestSibs ms tree h h t).length + (t.leaves h).length ≤
      2^k + (h-k) * (t.leaves h).length := by
  have upper (m : Nat) (hm : k+m ≤ h) :
      active 0 t + area t (k+m) ≤ 2^k + m * active h t := by
    induction m with
    | zero => simpa using area_top ht hk
    | succ m ih =>
      have e := ih (by omega)
      have f := active_mono ht (a := k+m) (b := h) (by omega) (by omega)
      rw [← Nat.add_assoc,area,Nat.succ_mul]
      omega
  rw [← active_leaves ht, telescope (ms := ms) tree ht (Nat.le_refl _)]
  simpa only [Nat.add_sub_of_le hk] using upper (h-k) (by omega)

def Spread (h q : Nat) (t : PTree) := ∀ d ≤ h, active d t = min (2^d) q

/-- Split q as evenly as possible between the two subtrees.
This gives a witness for every feasible distinct count. -/
theorem spread_exists (h q : Nat) (feasible : q ≤ 2^h) :
    ∃ t, Shaped h t ∧ Spread h q t := by
  induction h generalizing q with
  | zero =>
    have casesq : q = 0 ∨ q = 1 := by simp at feasible; omega
    rcases casesq with rfl | rfl
    · exact ⟨.hidden [], .hidden _ _, fun d hd => by
        have : d = 0 := by omega
        simp [this, active, hasLeaf]⟩
    · exact ⟨.leaf [], .leaf _, fun d hd => by
        have : d = 0 := by omega
        simp [this, active, hasLeaf]⟩
  | succ h ih =>
    rw [Nat.pow_succ] at feasible
    obtain ⟨l, hl, sl⟩ := ih (q/2) (by omega)
    obtain ⟨r, hr, sr⟩ := ih ((q+1)/2) (by omega)
    refine ⟨.node l r, .node hl hr, ?_⟩
    intro d hd
    cases d with
    | zero =>
      have e := sl 0 (by omega)
      have f := sr 0 (by omega)
      cases el : hasLeaf l <;> cases er : hasLeaf r <;>
        simp [active, hasLeaf, el, er] at e f ⊢ <;> omega
    | succ d =>
      rw [active, sl d (by omega), sr d (by omega), Nat.pow_succ]
      omega

/-- Depth k fits q slots and each earlier depth has at most q slots.
Adjacent choices tie at exact powers of two. -/
def Split (q k : Nat) := q ≤ 2^k ∧ ∀ d < k, 2^d ≤ q

theorem spread_count [Permutation] {ms : MerkleSuite} (tree : Nat) {k q : Nat} (ht : Shaped h t)
    (hq : 0 < q) (hk : k ≤ h) (split : Split q k) (sp : Spread h q t) :
    (honestSibs ms tree h h t).length + q = 2^k + (h-k)*q := by
  have after (d : Nat) (lo : k ≤ d) (hi : d ≤ h) : active d t = q := by
    rw [sp d hi, Nat.min_eq_right (Nat.le_trans split.1
      (Nat.pow_le_pow_right (by decide) lo))]
  have before (d : Nat) (hd : d ≤ k) : active 0 t + area t d = 2^d := by
    induction d with
    | zero => rw [sp 0 (by omega), area, Nat.add_zero, Nat.min_eq_left hq]
    | succ d ih =>
      rw [area, ← Nat.add_assoc, ih (by omega), sp d (by omega),
        Nat.min_eq_left (split.2 d hd), Nat.pow_succ]
      omega
  have e (m : Nat) (hm : k+m ≤ h) :
      active 0 t + area t (k+m) = 2^k + m*q := by
    induction m with
    | zero => simpa using before k (by omega)
    | succ m ih =>
      rw [← Nat.add_assoc, area, ← Nat.add_assoc, ih (by omega),
        after (k+m) (by omega) (by omega), Nat.succ_mul, Nat.add_assoc]
  have tsc := telescope (ms := ms) tree ht (Nat.le_refl _)
  rw [after h hk (by omega)] at tsc
  rw [tsc]
  simpa only [Nat.add_sub_of_le hk] using e (h-k) (by omega)

def maximum (h q k : Nat) := 2^k - q + (h-k)*q

theorem sharp [Permutation] {ms : MerkleSuite} (tree h q k : Nat) (hq : 0 < q) (hk : k ≤ h) (hs : Split q k) :
    (∀ t : PTree, Shaped h t → (t.leaves h).length = q →
      (honestSibs ms tree h h t).length ≤ maximum h q k) ∧
    ∃ t : PTree, Shaped h t ∧ (t.leaves h).length = q ∧
      (honestSibs ms tree h h t).length = maximum h q k := by
  have le := hs.1
  constructor
  · intro t ht count
    have e := sibling_bound (ms := ms) tree k ht hk
    rw [count] at e
    unfold maximum
    omega
  · have feasible := Nat.le_trans le (Nat.pow_le_pow_right (by decide) hk)
    obtain ⟨t,ht,sp⟩ := spread_exists h q feasible
    have e := spread_count (ms := ms) tree ht hq hk hs sp
    refine ⟨t, ht, ?_, ?_⟩
    · rw [← active_leaves ht, sp h (by omega), Nat.min_eq_right feasible]
    · unfold maximum
      omega

/-! Dropping the four low bits, as in the transition from base
fibers to extension fibers. Truncation builds an index witness only.
The second-stage tree may have entirely different digests. -/

def indices (h : Nat) (t : PTree) := (t.leaves h).map Prod.fst

theorem distinct (ht : Shaped h t) : (indices h t).Nodup :=
  (leaves_bound ht).2.imp (fun e => Nat.ne_of_lt e)

def truncate : Nat → PTree → PTree
  | 0, t => if hasLeaf t then .leaf [] else .hidden []
  | d+1, .node l r => .node (truncate d l) (truncate d r)
  | _+1, _ => .hidden []

theorem trunc_shape (d : Nat) (t : PTree) : Shaped d (truncate d t) := by
  induction d generalizing t with
  | zero => simp only [truncate]; split <;> constructor
  | succ d ih =>
    cases t <;> simp only [truncate] <;> constructor <;> apply ih

theorem trunc_live (d : Nat) (hd : d ≤ h) (ht : Shaped h t) :
    hasLeaf (truncate d t) = hasLeaf t := by
  induction d generalizing t h with
  | zero => cases e : hasLeaf t <;> simp [truncate,e,hasLeaf]
  | succ d ih =>
    cases ht with
    | hidden => rfl
    | leaf => omega
    | node hl hr =>
      simp only [truncate,hasLeaf,ih (Nat.le_of_succ_le_succ hd) hl,
        ih (Nat.le_of_succ_le_succ hd) hr]

theorem trunc_active (k : Nat) (kd : k ≤ d) (dh : d ≤ h) (ht : Shaped h t) :
    active k (truncate d t) = active k t := by
  induction k generalizing d t h with
  | zero => simp only [active, trunc_live d dh ht]
  | succ k ih =>
    cases d with
    | zero => omega
    | succ d =>
      cases ht with
      | hidden => rfl
      | leaf => omega
      | node hl hr =>
        simp only [truncate,active,ih (Nat.le_of_succ_le_succ kd) (Nat.le_of_succ_le_succ dh) hl,
          ih (Nat.le_of_succ_le_succ kd) (Nat.le_of_succ_le_succ dh) hr]

private theorem node_indices (k : Nat) (l r : PTree) :
    indices (k+1) (.node l r) = indices k l ++ (indices k r).map (fun x => x + 2^k) := by
  simp [indices,leaves,List.map_map,sh,Function.comp_def]

theorem trunc_indices (d r : Nat) (ht : Shaped (d+r) t) (i : Nat) :
    i ∈ indices d (truncate d t) ↔ ∃ j ∈ indices (d+r) t, j / 2^r = i := by
  induction d generalizing i t with
  | zero =>
    rw [Nat.zero_add] at ht ⊢
    cases live : hasLeaf t with
    | false => simp [truncate,live,indices,leaves,leaves_nil_of_hasLeaf live]
    | true =>
      have ex : ∃ p, p ∈ t.leaves r := by
        have h := active_mono ht (Nat.zero_le r) (Nat.le_refl r)
        rw [active_leaves ht,active,live] at h
        exact List.exists_mem_of_ne_nil _ (fun e => by simp [e] at h)
      simp only [truncate,live,↓reduceIte,indices,leaves,List.map_cons,List.map_nil,
        List.mem_singleton]
      constructor
      · intro e
        obtain ⟨p,hp⟩ := ex
        exact ⟨p.1,List.mem_map.mpr ⟨p,hp,rfl⟩,
          (Nat.div_eq_of_lt ((leaves_bound ht).1 p hp)).trans e.symm⟩
      · rintro ⟨j,hj,eq⟩
        obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hj
        exact eq.symm.trans (Nat.div_eq_of_lt ((leaves_bound ht).1 p hp))
  | succ d ih =>
    rw [Nat.succ_add] at ht ⊢
    cases ht with
    | hidden => simp [truncate,indices,leaves]
    | @node k l u hl hu =>
      rw [truncate,node_indices,node_indices]
      simp only [List.mem_append,List.mem_map,ih hl,ih hu,or_and_right,exists_or]
      have div (j : Nat) : (j + 2^(d+r)) / 2^r = j / 2^r + 2^d := by
        rw [Nat.pow_add, Nat.add_mul_div_right _ _ (by exact Nat.pow_pos (by decide))]
      constructor
      · rintro (left | ⟨x,⟨j,hj,rfl⟩,rfl⟩)
        · exact .inl left
        · exact .inr ⟨_,⟨j,hj,rfl⟩,div j⟩
      · rintro (left | ⟨_,⟨j,hj,rfl⟩,rfl⟩)
        · exact .inl left
        · exact .inr ⟨_,⟨j,hj,rfl⟩,(div j).symm⟩

/-- Draws may repeat in any order. Stage 1 opens distinct high addresses. -/
structure Schedule (draws : List Nat) (base ext : PTree) : Prop where
  count : draws.length = 116
  base_shape : Shaped 19 base
  ext_shape : Shaped 15 ext
  drawn : ∀ i, i ∈ indices 19 base ↔ i ∈ draws
  shifted : ∀ i, i ∈ indices 15 ext ↔ ∃ j ∈ indices 19 base, j >>> 4 = i

variable {draws : List Nat} {base ext : PTree}

theorem shifted_count (s : Schedule draws base ext) :
    (ext.leaves 15).length = active 15 base := by
  have same (i : Nat) : i ∈ indices 15 ext ↔ i ∈ indices 15 (truncate 15 base) := by
    rw [s.shifted, trunc_indices 15 4 s.base_shape]
    simp only [Nat.shiftRight_eq_div_pow]
  have eq := Nat.le_antisymm
    ((distinct s.ext_shape).length_le_of_subset (fun {i} hi => (same i).mp hi))
    ((distinct (trunc_shape 15 base)).length_le_of_subset (fun {i} hi => (same i).mpr hi))
  rw [← trunc_active 15 (Nat.le_refl _) (by decide) s.base_shape, active_leaves (trunc_shape _ _)]
  simpa only [indices, List.length_map] using eq

theorem feasible (s : Schedule draws base ext) :
    let q := (base.leaves 19).length
    let p := (ext.leaves 15).length
    0 < p ∧ p ≤ q ∧ q ≤ 116 ∧ q ≤ 16*p := by
  have upper := (distinct s.base_shape).length_le_of_subset
    (show indices 19 base ⊆ draws from fun {i} hi => (s.drawn i).mp hi)
  rw [indices,List.length_map,s.count] at upper
  have pos : 0 < (base.leaves 19).length := by
    obtain ⟨i,hi⟩ := List.exists_mem_of_ne_nil draws (fun e => by
      have f := s.count; rw [e] at f; contradiction)
    have e := List.length_pos_of_mem ((s.drawn i).mpr hi)
    simpa only [indices,List.length_map] using e
  dsimp only
  rw [shifted_count s, ← active_leaves s.base_shape]
  rw [← active_leaves s.base_shape] at upper pos
  have e := children s.base_shape (d := 15) (by decide)
  have f := children s.base_shape (d := 16) (by decide)
  have g := children s.base_shape (d := 17) (by decide)
  have j := children s.base_shape (d := 18) (by decide)
  simp only [Nat.reduceAdd] at e f g j
  omega

/-- SSP1 profile with the length prefix and the measured fixed parts.
Every opened base fiber removes exactly one extension symbol. -/
def frame [Permutation] (ms : MerkleSuite) (base ext : PTree) : Nat :=
  8 + 294008 + 64*8*(base.leaves 19).length +
    40*(16*(ext.leaves 15).length - (base.leaves 19).length) +
    48*((honestSibs ms 0 19 19 base).length + (honestSibs ms 1 15 15 ext).length)

theorem payment_bound [Permutation] {ms : MerkleSuite} (s : Schedule draws base ext) :
    (honestSibs ms 0 19 19 base).length ≤ 1404 ∧
    (honestSibs ms 1 15 15 ext).length ≤ 940 ∧ frame ms base ext ≤ 535520 := by
  have sizes := feasible s
  have e := sibling_bound (ms := ms) 0 7 s.base_shape (by decide)
  have f := sibling_bound (ms := ms) 1 7 s.ext_shape (by decide)
  unfold frame
  omega

theorem payment_sharp [Permutation] {ms : MerkleSuite} :
    ∃ draws base ext, Schedule draws base ext ∧
      (honestSibs ms 0 19 19 base).length = 1404 ∧
      (honestSibs ms 1 15 15 ext).length = 940 ∧ frame ms base ext = 535520 := by
  obtain ⟨b,hb,sb⟩ := spread_exists 19 116 (by decide)
  let u := truncate 15 b
  have hu : Shaped 15 u := trunc_shape _ _
  have su : Spread 15 116 u := by
    intro i hi
    rw [trunc_active i hi (by decide) hb, sb i (by omega)]
  have split : Split 116 7 := by
    refine ⟨by decide, fun d hd => ?_⟩
    exact Nat.le_trans (Nat.pow_le_pow_right (by decide) (show d ≤ 6 by omega)) (by decide)
  have count : (b.leaves 19).length = 116 := by
    rw [← active_leaves hb,sb 19 (by decide)]; decide
  have count' : (u.leaves 15).length = 116 := by
    rw [← active_leaves hu,su 15 (by decide)]; decide
  have e := spread_count (ms := ms) 0 hb (by decide : 0 < 116) (by decide) split sb
  have f := spread_count (ms := ms) 1 hu (by decide : 0 < 116) (by decide) split su
  refine ⟨indices 19 b,b,u,⟨by simp [indices,count],hb,hu,fun _ => Iff.rfl,?_⟩,?_⟩
  · intro i
    simp only [Nat.shiftRight_eq_div_pow]
    exact trunc_indices 15 4 hb i
  · unfold frame
    omega

open Dsig.Spine.BinPcsVerify (rootFromOpening)

/-- Specialize BinPcsPaths.climbAll_cut to identify the *same* list
measured above as the input that successfully replays the opening. -/
theorem replay [Permutation] {ms : MerkleSuite} (tree : Nat) (ht : Shaped h t) (lo : 0 < h) (hi : h < 64)
    (pos : 0 < (t.leaves h).length) :
    rootFromOpening ms tree h (t.leaves h) (honestSibs ms tree h h t) =
      some (t.hash ms tree h 0) := by
  have ne : t.leaves h ≠ [] := List.ne_nil_of_length_pos pos
  have live : hasLeaf t = true := by
    cases e : hasLeaf t
    · exact absurd (leaves_nil_of_hasLeaf e) ne
    · rfl
  have inc := (increasing_iff _).mpr (leaves_bound ht).2
  have last := List.getLast?_eq_some_getLast ne
  have in_range : ((t.leaves h).getLast ne).1 >>> h = 0 := by
    rw [Nat.shiftRight_eq_div_pow]
    exact Nat.div_eq_of_lt ((leaves_bound ht).1 _ (List.mem_of_getLast? last))
  have inputs := (cut_leaves (ms := ms) tree h 0 1 t ht).symm
  simp only [Nat.zero_add, Nat.one_mul] at inputs
  have run := climbAll_cut (ms := ms) tree h h t ht (Nat.le_refl _) []
  rw [List.append_nil, Nat.sub_self, Nat.zero_add] at run
  simp only [cut, live, ↓reduceIte, List.map_cons, List.map_nil] at run
  simp only [rootFromOpening, List.isEmpty_iff, ne, inc, Bool.not_true, Bool.or_false,
    Nat.ne_of_gt lo, ↓reduceIte, last, Option.map_some, Option.getD_some, in_range,
    Nat.not_le_of_lt hi, ne_eq, not_true_eq_false, or_self, inputs, run, List.headD_cons,
    hp, Nat.pow_zero, Nat.sub_self]

theorem payment_replay [Permutation] {ms : MerkleSuite} (s : Schedule draws base ext) :
    rootFromOpening ms 0 19 (base.leaves 19) (honestSibs ms 0 19 19 base) =
      some (base.hash ms 0 19 0) ∧
    rootFromOpening ms 1 15 (ext.leaves 15) (honestSibs ms 1 15 15 ext) =
      some (ext.hash ms 1 15 0) ∧ frame ms base ext ≤ 535520 := by
  have sizes := feasible s
  exact ⟨replay 0 s.base_shape (by decide) (by decide) (Nat.lt_of_lt_of_le sizes.1 sizes.2.1),
    replay 1 s.ext_shape (by decide) (by decide) sizes.1, (payment_bound s).2.2⟩

#assert_std_axioms replay payment_replay active_cut active_leaves children level telescope sibling_bound sharp
  trunc_indices shifted_count feasible payment_bound payment_sharp
end MergedFrame

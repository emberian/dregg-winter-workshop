import Dsig.Logic.WfsSingleRank

/-! CSR scans for all three level conventions. The lists in the decoding
function and the quantified certificate predicates occur only in proofs.
Array indices are Lean small naturals bounded by the 32-bit CSR dimensions. -/
namespace Dsig.Logic.WfsSingleRank
open Dsig.Logic.WfsDualRank
set_option autoImplicit false

structure FlatProgram where
  n : UInt32
  ruleHead : Array UInt32
  posOff : Array UInt32
  posAtoms : Array UInt32
  negOff : Array UInt32
  negAtoms : Array UInt32
  deriving Inhabited

abbrev Levels := Array UInt32
abbrev Values := Array UInt8

@[inline] def readLevel (x : Levels) (i : Nat) : Nat := (x.getD i 0).toNat
@[inline] def flatT (v : Values) (i : Nat) := v.getD i 0 == 1
@[inline] def flatF (v : Values) (i : Nat) := v.getD i 0 == 2

@[inline] def allN (n : Nat) (p : Nat → Bool) : Bool :=
  n.fold (fun i _ b => b && p i) true

theorem allN_iff (n : Nat) (p : Nat → Bool) : allN n p = true ↔ ∀ i, i < n → p i = true := by
  unfold allN
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.fold_succ, Bool.and_eq_true, ih]
    exact ⟨fun ⟨h,hn⟩ i hi => (Nat.lt_succ_iff_lt_or_eq.mp hi).elim (h i) (fun e => e.symm ▸ hn),
      fun h => ⟨fun i hi => h i (by omega), h n (by omega)⟩⟩

namespace FlatProgram

def ofGround (P : GroundProgram) : FlatProgram := Id.run do
  let mut heads := #[]
  let mut po := #[0]
  let mut no := #[0]
  let mut ps := #[]
  let mut ns := #[]
  for r in P.rules do
    heads := heads.push r.head.toUInt32
    for a in r.pos do ps := ps.push a.toUInt32
    for a in r.neg do ns := ns.push a.toUInt32
    po := po.push ps.size.toUInt32
    no := no.push ns.size.toUInt32
  return ⟨P.numAtoms.toUInt32, heads, po, ps, no, ns⟩

def segment (off atoms : Levels) (i : Nat) : List Nat :=
  let lo := readLevel off i
  (List.range (readLevel off (i+1) - lo)).map fun j => readLevel atoms (lo+j)

def rule (P : FlatProgram) (i : Nat) : GroundRule :=
  ⟨readLevel P.ruleHead i, segment P.posOff P.posAtoms i, segment P.negOff P.negAtoms i⟩

def toGround (P : FlatProgram) : GroundProgram :=
  ⟨P.n.toNat, (List.range P.ruleHead.size).map P.rule⟩

def layout (P : FlatProgram) : Bool :=
  let m := P.ruleHead.size
  decide (0 < P.n.toNat ∧ m < 2^32 ∧ P.posAtoms.size + P.negAtoms.size < 2^32 ∧
    P.posOff.size = m+1 ∧ P.negOff.size = m+1 ∧
    readLevel P.posOff 0 = 0 ∧ readLevel P.negOff 0 = 0 ∧
    readLevel P.posOff m = P.posAtoms.size ∧ readLevel P.negOff m = P.negAtoms.size) &&
  allN m fun i => decide (readLevel P.posOff i ≤ readLevel P.posOff (i+1) ∧
                          readLevel P.negOff i ≤ readLevel P.negOff (i+1))

def WF (P : FlatProgram) : Prop := P.layout = true ∧ P.toGround.WF

theorem WF.rules_lt {P : FlatProgram} (wf : P.WF) : P.toGround.rules.length < 2^32 := by
  simpa [toGround] using (of_decide_eq_true (Bool.and_eq_true_iff.mp wf.1).1).2.1

end FlatProgram

def ValidValues (P : FlatProgram) (v : Values) : Prop :=
  v.size = P.n.toNat ∧ ∀ i, i < P.n.toNat → (v.getD i 0).toNat < 3

/-- With a third column the true support compares (stage, lower)
lexicographically, and a negative blocker may tie the head's stage. -/
structure LevelCert (P : GroundProgram) (t f : AtomSet) (triple : Bool)
    (stage lower upper : Nat → Nat) : Prop where
  closed : ∀ r ∈ P.rules, (∀ b ∈ r.pos, t b = true) → (∀ c ∈ r.neg, f c = true) → t r.head = true
  blocked : ∀ r ∈ P.rules, f r.head = true →
    (∃ b ∈ r.pos, f b = true ∧ stage b ≤ stage r.head) ∨
    (∃ c ∈ r.neg, t c = true ∧ (if triple then stage c ≤ stage r.head else stage c < stage r.head))
  strict : ∀ a, a < P.numAtoms → t a = true →
    ∃ r ∈ P.rules, r.head = a ∧
      (∀ b ∈ r.pos, t b = true ∧ (stage b < stage a ∨
        (triple = true ∧ stage b = stage a ∧ lower b < lower a))) ∧
      (∀ c ∈ r.neg, f c = true ∧ stage c < stage a)
  supported : ∀ a, a < P.numAtoms → f a = false →
    ∃ r ∈ P.rules, r.head = a ∧
      (∀ b ∈ r.pos, f b = false ∧ upper b < upper a) ∧ (∀ c ∈ r.neg, t c = false)

namespace FlatScan

structure Input where
  n : Nat
  v : Values
  triple : Bool
  stage : Levels
  lower : Levels
  upper : Levels

structure Flags where
  inside : Bool
  fires : Bool
  block : Bool
  strict : Bool
  support : Bool

def start : Flags := ⟨true,true,false,true,true⟩

@[inline] def pos (x : Input) (h : Nat) (s : Flags) (a : Nat) : Flags :=
  let ta := flatT x.v a
  let fa := flatF x.v a
  let sa := readLevel x.stage a
  let sh := readLevel x.stage h
  let before := decide (sa < sh) || (x.triple && decide (sa = sh) &&
    decide (readLevel x.lower a < readLevel x.lower h))
  ⟨s.inside && decide (a < x.n), s.fires && ta, s.block || (fa && decide (sa ≤ sh)),
   s.strict && (ta && before), s.support && (!fa && decide (readLevel x.upper a < readLevel x.upper h))⟩

@[inline] def neg (x : Input) (h : Nat) (s : Flags) (a : Nat) : Flags :=
  let ta := flatT x.v a
  let fa := flatF x.v a
  let sa := readLevel x.stage a
  let sh := readLevel x.stage h
  let lt := decide (sa < sh)
  ⟨s.inside && decide (a < x.n), s.fires && fa,
   s.block || (ta && (if x.triple then decide (sa ≤ sh) else lt)),
   s.strict && (fa && lt), s.support && !ta⟩

@[inline] def slice (off atoms : Levels) (i : Nat) (f : Flags → Nat → Flags) (s : Flags) : Flags :=
  let lo := readLevel off i
  (readLevel off (i+1) - lo).fold (fun j _ acc => f acc (readLevel atoms (lo+j))) s

structure Pass where
  ok : Bool
  strict : Array Bool
  support : Array Bool

@[noinline] def mark (ok : Bool) (h : Nat) (a b : Bool) (u v : Array Bool) : Pass :=
  ⟨ok, if a then u.setIfInBounds h true else u, if b then v.setIfInBounds h true else v⟩

@[inline] def step (P : FlatProgram) (x : Input) (s : Pass) (i : Nat) : Pass :=
  let h := readLevel P.ruleHead i
  let p := slice P.posOff P.posAtoms i (pos x h) start
  let b := slice P.negOff P.negAtoms i (neg x h) p
  mark (s.ok && (decide (h < x.n) && b.inside && (!b.fires || flatT x.v h) &&
    (!flatF x.v h || b.block))) h b.strict b.support s.strict s.support

def scan (P : FlatProgram) (x : Input) : Pass :=
  P.ruleHead.size.fold (fun i _ s => step P x s i)
    ⟨true, Array.replicate x.n false, Array.replicate x.n false⟩

def check (P : FlatProgram) (v : Values) (triple bounded : Bool) (k l u : Levels) : Bool :=
  let n := P.n.toNat
  P.layout && decide (v.size = n ∧ k.size = n ∧ l.size = n ∧ u.size = n) &&
    (let s := scan P ⟨n,v,triple,k,l,u⟩
     s.ok && allN n fun a =>
       decide ((v.getD a 0).toNat < 3) && (!bounded || decide (readLevel k a < n)) &&
       (!flatT v a || s.strict.getD a false) && (flatF v a || s.support.getD a false))

private theorem fold_eq {α : Type} (n : Nat) (f : α → Nat → α) (s : α) :
    n.fold (fun i _ a => f a i) s = (List.range n).foldl f s := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Nat.fold_succ, ih, List.range_succ, List.foldl_append]; rfl

private theorem slice_eq (off atoms : Levels) (i : Nat) (f : Flags → Nat → Flags) (s : Flags) :
    slice off atoms i f s = (FlatProgram.segment off atoms i).foldl f s := by
  unfold slice FlatProgram.segment
  simp only [List.foldl_map]
  exact fold_eq _ (fun a j => f a (readLevel atoms (readLevel off i + j))) _

private def strictB (x : Input) (r : GroundRule) :=
  r.pos.all (fun a => flatT x.v a && (decide (readLevel x.stage a < readLevel x.stage r.head) ||
    (x.triple && decide (readLevel x.stage a = readLevel x.stage r.head) &&
      decide (readLevel x.lower a < readLevel x.lower r.head)))) &&
  r.neg.all (fun a => flatF x.v a && decide (readLevel x.stage a < readLevel x.stage r.head))

private def supportB (x : Input) (r : GroundRule) :=
  r.pos.all (fun a => !flatF x.v a && decide (readLevel x.upper a < readLevel x.upper r.head)) &&
  r.neg.all (fun a => !flatT x.v a)

private def good (x : Input) (r : GroundRule) :=
  decide (r.head < x.n) && (r.pos.all (· < x.n) && r.neg.all (· < x.n)) &&
    (!(r.pos.all (flatT x.v) && r.neg.all (flatF x.v)) || flatT x.v r.head) &&
    (!flatF x.v r.head || (r.pos.any (fun a => flatF x.v a &&
      decide (readLevel x.stage a ≤ readLevel x.stage r.head)) ||
      r.neg.any (fun a => flatT x.v a && (if x.triple then
        decide (readLevel x.stage a ≤ readLevel x.stage r.head) else
        decide (readLevel x.stage a < readLevel x.stage r.head)))))

private theorem pos_eq (x : Input) (h : Nat) (xs : List Nat) (s : Flags) :
    xs.foldl (pos x h) s =
      ⟨s.inside && xs.all (· < x.n), s.fires && xs.all (flatT x.v),
        s.block || xs.any (fun a => flatF x.v a && decide (readLevel x.stage a ≤ readLevel x.stage h)),
        s.strict && xs.all (fun a => flatT x.v a && (decide (readLevel x.stage a < readLevel x.stage h) ||
          (x.triple && decide (readLevel x.stage a = readLevel x.stage h) &&
            decide (readLevel x.lower a < readLevel x.lower h)))),
        s.support && xs.all (fun a => !flatF x.v a && decide (readLevel x.upper a < readLevel x.upper h))⟩ := by
  induction xs generalizing s with
  | nil => simp
  | cons a xs ih => rw [List.foldl_cons, ih]; simp [pos, Bool.and_assoc, Bool.or_assoc]

private theorem neg_eq (x : Input) (h : Nat) (xs : List Nat) (s : Flags) :
    xs.foldl (neg x h) s =
      ⟨s.inside && xs.all (· < x.n), s.fires && xs.all (flatF x.v),
        s.block || xs.any (fun a => flatT x.v a && (if x.triple then
          decide (readLevel x.stage a ≤ readLevel x.stage h) else
          decide (readLevel x.stage a < readLevel x.stage h))),
        s.strict && xs.all (fun a => flatF x.v a && decide (readLevel x.stage a < readLevel x.stage h)),
        s.support && xs.all (fun a => !flatT x.v a)⟩ := by
  induction xs generalizing s with
  | nil => simp
  | cons a xs ih => rw [List.foldl_cons, ih]; simp [neg, Bool.and_assoc, Bool.or_assoc]

private theorem step_eq (P : FlatProgram) (x : Input) (s : Pass) (i : Nat) :
    step P x s i = mark (s.ok && good x (P.rule i)) (P.rule i).head
      (strictB x (P.rule i)) (supportB x (P.rule i)) s.strict s.support := by
  simp [step, slice_eq, neg_eq, pos_eq, start, good, strictB, supportB, FlatProgram.rule]; rfl

private theorem get_mark (s : Array Bool) (x a : Nat) (ha : a < s.size) (b : Bool) :
    (if b then s.setIfInBounds x true else s).getD a false =
      (s.getD a false || (decide (x = a) && b)) := by
  cases b <;> by_cases h : x = a <;> simp [h, Array.getD_eq_getD_getElem?, ha]

private def found (rs : List GroundRule) (f : GroundRule → Bool) (a : Nat) :=
  rs.any fun r => decide (r.head = a) && f r

private theorem pass_eq (P : FlatProgram) (x : Input) (s : Pass) (is : List Nat) :
    let o := is.foldl (step P x) s
    let rs := is.map P.rule
    o.ok = (s.ok && rs.all (good x)) ∧
    (∀ a, a < s.strict.size → o.strict.getD a false = (s.strict.getD a false || found rs (strictB x) a)) ∧
    (∀ a, a < s.support.size → o.support.getD a false = (s.support.getD a false || found rs (supportB x) a)) := by
  induction is generalizing s with
  | nil => simp [found]
  | cons i is ih =>
    obtain ⟨ho, ht, hu⟩ := ih (step P x s i)
    simp only [List.foldl_cons,List.map_cons]
    refine ⟨?_,?_,?_⟩
    · rw [ho, step_eq]; simp [mark, Bool.and_assoc]
    · intro a ha
      rw [ht a (by rw [step_eq]; unfold mark; split <;> simpa), step_eq]
      simp [mark, get_mark _ _ _ ha, found, Bool.or_assoc]
    · intro a ha
      rw [hu a (by rw [step_eq]; unfold mark; split <;> split <;> simpa), step_eq]
      simp [mark, get_mark _ _ _ ha, found, Bool.or_assoc]

private theorem scan_eq (P : FlatProgram) (x : Input) :
    (scan P x).ok = P.toGround.rules.all (good x) ∧
    ∀ a, a < x.n → (scan P x).strict.getD a false = found P.toGround.rules (strictB x) a ∧
      (scan P x).support.getD a false = found P.toGround.rules (supportB x) a := by
  unfold scan
  rw [fold_eq _ (step P x)]
  obtain ⟨ho, ht, hu⟩ := pass_eq P x ⟨true, Array.replicate x.n false, Array.replicate x.n false⟩
    (List.range P.ruleHead.size)
  refine ⟨ho, fun a ha => ⟨?_,?_⟩⟩
  · rw [ht a (by simpa)]; simp [Array.getD_eq_getD_getElem?, ha, FlatProgram.toGround]
  · rw [hu a (by simpa)]; simp [Array.getD_eq_getD_getElem?, ha, FlatProgram.toGround]

private theorem imp (x y : Bool) : (!x || y) = true ↔ (x = true → y = true) := by
  cases x <;> simp

private theorem imp' (x y : Bool) : (x || y) = true ↔ (x = false → y = true) := by
  cases x <;> simp

private theorem check_iff (P : FlatProgram) (v : Values) (tr bd : Bool) (k l u : Levels) :
    check P v tr bd k l u = true ↔ P.WF ∧ ValidValues P v ∧ k.size = P.n.toNat ∧
      l.size = P.n.toNat ∧ u.size = P.n.toNat ∧ (bd = true → ∀ a, a < P.n.toNat → readLevel k a < P.n.toNat) ∧
      LevelCert P.toGround (flatT v) (flatF v) tr (readLevel k) (readLevel l) (readLevel u) := by
  let x : Input := ⟨P.n.toNat,v,tr,k,l,u⟩
  obtain ⟨ho,hm⟩ := scan_eq P x
  have h₀ : 0 < P.n.toNat ∨ P.layout = false := by
    unfold FlatProgram.layout
    by_cases h : 0 < P.n.toNat <;> simp [h]
  have hn : P.n.toNat < 2^32 := P.n.toNat_lt
  have cond (a b : Nat) : (if tr then decide (a ≤ b) else decide (a < b)) = true ↔
      (if tr then a ≤ b else a < b) := by cases tr <;> simp
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, allN_iff, imp, imp' (flatF v _) ((scan _ _).support.getD _ _)]
  change (P.layout = true ∧ _) ∧ ((scan P x).ok = true ∧ _) ↔ _
  rw [ho]
  simp only [List.all_eq_true, good, Bool.and_eq_true, decide_eq_true_eq, imp, and_imp, x]
  simp only [
    Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq, cond]
  constructor
  · rintro ⟨⟨layout,hv,hk,hl,hu⟩,rules,atoms⟩
    refine ⟨⟨layout, h₀.resolve_right (by simp [layout]), hn, ?_⟩,
      ⟨hv, fun a ha => (atoms a ha).1.1.1⟩, hk, hl, hu,
      fun hb a ha => (atoms a ha).1.1.2 hb, ⟨?_,?_,?_,?_⟩⟩
    · intro r hr; exact (rules r hr).1.1
    · intro r hr; exact (rules r hr).1.2
    · intro r hr; exact (rules r hr).2
    · intro a ha ht
      have m := (hm a ha).1.symm.trans ((atoms a ha).1.2 ht)
      simp only [found, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at m
      obtain ⟨r,hr,e,h⟩ := m
      exact ⟨r,hr,e,by simpa [strictB,x,e,and_assoc] using h⟩
    · intro a ha hf
      have m := (hm a ha).2.symm.trans ((atoms a ha).2 hf)
      simp only [found, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at m
      obtain ⟨r,hr,e,h⟩ := m
      exact ⟨r,hr,e,by simpa [supportB,x,e] using h⟩
  · rintro ⟨⟨layout,_,_,inR⟩,⟨hv,hval⟩,hk,hl,hu,bound,cert⟩
    refine ⟨⟨layout,hv,hk,hl,hu⟩,fun r hr => ⟨⟨inR r hr,cert.closed r hr⟩, cert.blocked r hr⟩,?_⟩
    intro a ha
    refine ⟨⟨⟨hval a ha,fun hb => bound hb a ha⟩,?_⟩,?_⟩
    · intro ht
      obtain ⟨r,hr,e,h⟩ := cert.strict a ha ht
      apply (hm a ha).1.trans
      exact List.any_eq_true.mpr ⟨r,hr,by simpa [strictB,x,e,and_assoc] using h⟩
    · intro hf
      obtain ⟨r,hr,e,h⟩ := cert.supported a ha hf
      apply (hm a ha).2.trans
      exact List.any_eq_true.mpr ⟨r,hr,by simpa [supportB,x,e] using h⟩

end FlatScan

def checkSingleFlat (P : FlatProgram) (v : Values) (k : Levels) :=
  FlatScan.check P v false true k k k

def checkDualFlat (P : FlatProgram) (v : Values) (k u : Levels) :=
  FlatScan.check P v false false k k u

def checkTripleFlat (P : FlatProgram) (v : Values) (k l u : Levels) :=
  FlatScan.check P v true false k l u

theorem flat_bounds {P : FlatProgram} {v : Values} (hv : ValidValues P v) (a : Nat) :
    (flatT v a = true → a < P.n.toNat) ∧ (flatF v a = true → a < P.n.toNat) ∧
      ¬ (flatT v a = true ∧ flatF v a = true) := by
  by_cases h : a < P.n.toNat
  · simp [flatT, flatF, h]; grind
  · have le : v.size ≤ a := by rw [hv.1]; omega
    simp [flatT, flatF, Array.getD_eq_getD_getElem?, Array.getElem?_eq_none le]

theorem checkSingleFlat_iff_wf (P : FlatProgram) (v : Values) (k : Levels) :
    checkSingleFlat P v k = true ↔ P.WF ∧ ValidValues P v ∧ k.size = P.n.toNat ∧
      SingleRankCert P.toGround (flatT v) (flatF v) (readLevel k) := by
  rw [checkSingleFlat, FlatScan.check_iff]
  constructor
  · rintro ⟨wf,hv,hk,_,_,bd,c⟩
    refine ⟨wf,hv,hk,⟨⟨fun a => (flat_bounds hv a).1,fun a => (flat_bounds hv a).2.1,
      fun a _ => (flat_bounds hv a).2.2, bd rfl, c.closed,?_,?_⟩,?_⟩⟩
    · intro a ht
      simpa using c.strict a ((flat_bounds hv a).1 ht) ht
    · intro a hf r hr he
      subst a
      simpa using c.blocked r hr hf
    · intro a ha _ hf
      obtain ⟨r,hr,he,hp,hn⟩ := c.supported a ha hf
      exact ⟨r,hr,he,hn,hp⟩
  · rintro ⟨wf,hv,hk,c⟩
    refine ⟨wf,hv,hk,hk,hk,fun _ => c.bounded_rank,⟨c.closed_t,?_,?_,?_⟩⟩
    · intro r hr hf
      simpa using c.f_unfounded _ hf r hr rfl
    · intro a _ ht; simpa using c.t_rank a ht
    · intro a ha hf
      obtain ⟨r,hr,he,hn,hp⟩ := c.s_rank a ha hf
      exact ⟨r,hr,he,hp,hn⟩

def levelWord (k : Levels) (a : Nat) := BitVec.ofNat 64 (readLevel k a)

theorem levelWord_nat (k : Levels) (a : Nat) : (levelWord k a).toNat = readLevel k a := by
  have : readLevel k a < 2^32 := (k.getD a 0).toNat_lt
  rw [levelWord,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]

private theorem blt (k : Levels) (a b : Nat) :
    (∃ d, borrow64Eq (levelWord k a) (levelWord k b) d ∧ d >>> 63 = 1#64) ↔ readLevel k a < readLevel k b := by
  have h := computeBorrow64_spec (levelWord k a) (levelWord k b)
  rw [← levelWord_nat, ← levelWord_nat k b]
  exact ⟨fun ⟨_,h,e⟩ => (borrow64Eq_lt_iff h).mp e,fun e => ⟨_,h,(borrow64Eq_lt_iff h).mpr e⟩⟩

private theorem ble (k : Levels) (a b : Nat) :
    (∃ d, borrow64Eq (levelWord k b) (levelWord k a) d ∧ d >>> 63 = 0#64) ↔ readLevel k a ≤ readLevel k b := by
  have h := computeBorrow64_spec (levelWord k b) (levelWord k a)
  rw [← levelWord_nat, ← levelWord_nat k b]
  exact ⟨fun ⟨_,h,e⟩ => (borrow64Eq_le_iff h).mp e,fun e => ⟨_,h,(borrow64Eq_le_iff h).mpr e⟩⟩

theorem checkDualFlat_iff_wf (P : FlatProgram) (v : Values) (k u : Levels) :
    checkDualFlat P v k u = true ↔ P.WF ∧ ValidValues P v ∧ k.size = P.n.toNat ∧
      u.size = P.n.toNat ∧ DualRankCert P.toGround (flatT v) (flatF v) (levelWord k) (levelWord u) := by
  rw [checkDualFlat, FlatScan.check_iff]
  constructor
  · rintro ⟨wf,hv,hk,_,hu,_,c⟩
    refine ⟨wf,hv,hk,hu,⟨fun a => (flat_bounds hv a).1,fun a => (flat_bounds hv a).2.1,
      fun a _ => (flat_bounds hv a).2.2,?_,?_,c.closed,?_,?_⟩⟩
    · intro a ht; simpa [blt] using c.strict a ((flat_bounds hv a).1 ht) ht
    · intro a hf r hr he
      subst a
      simpa [blt,ble] using c.blocked r hr hf
    · intro r hr hp hn
      apply Bool.eq_false_iff.mpr
      intro hf
      rcases c.blocked r hr hf with ⟨a,ha,h,_⟩ | ⟨a,ha,h,_⟩
      · exact Bool.noConfusion (h.symm.trans (hp a ha))
      · exact Bool.noConfusion (h.symm.trans (hn a ha))
    · intro a ha hf
      obtain ⟨r,hr,he,hp,hn⟩ := c.supported a ha hf
      exact ⟨r,hr,he,hn,by simpa [blt] using hp⟩
  · rintro ⟨wf,hv,hk,hu,c⟩
    refine ⟨wf,hv,hk,hk,hu,by simp,⟨c.closed_t,?_,?_,?_⟩⟩
    · intro r hr hf; simpa [blt,ble] using c.f_unfounded _ hf r hr rfl
    · intro a _ ht; simpa [blt] using c.t_rank a ht
    · intro a ha hf
      obtain ⟨r,hr,he,hn,hp⟩ := c.s_rank a ha hf
      exact ⟨r,hr,he,by simpa [blt] using hp,hn⟩

theorem checkTripleFlat_iff_wf (P : FlatProgram) (v : Values) (k l u : Levels) :
    checkTripleFlat P v k l u = true ↔ P.WF ∧ ValidValues P v ∧
      k.size = P.n.toNat ∧ l.size = P.n.toNat ∧ u.size = P.n.toNat ∧
      LevelCert P.toGround (flatT v) (flatF v) true (readLevel k) (readLevel l) (readLevel u) := by
  simp [checkTripleFlat, FlatScan.check_iff]

private def factPair : FlatProgram := ⟨2,#[0,1],#[0,0,1],#[0],#[0,0,0],#[]⟩

theorem flat_examples :
    checkSingleFlat factPair #[1,1] #[0,1] = true ∧
    checkDualFlat factPair #[1,1] #[0,1] #[0,1] = true ∧
    checkTripleFlat factPair #[1,1] #[0,0] #[0,1] #[0,1] = true ∧
    checkSingleFlat factPair #[1,1] #[0,0] = false ∧
    checkDualFlat factPair #[1,1] #[0,0] #[0,1] = false ∧
    checkTripleFlat factPair #[1,1] #[0,0] #[0,0] #[0,1] = false ∧
    checkSingleFlat { factPair with posOff := #[0,2,1] } #[1,1] #[0,1] = false := by decide

#assert_std_axioms checkSingleFlat_iff_wf checkDualFlat_iff_wf checkTripleFlat_iff_wf flat_examples
end Dsig.Logic.WfsSingleRank

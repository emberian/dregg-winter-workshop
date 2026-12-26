import Coordination.DenominationsEnumeration
import Coordination.DenominationsOptima

/-! # Upper certificates

Weighted assignments for each demand vector up to order. The check is a Boolean program on
natural numbers. An accepted list gives a rule with weights in every ordered field. -/
namespace Coordination.Denominations.Minimax
open OrderedField

variable {F : Type u} [OrderedField F]

def take (p : Nat) : Nat → List Nat → Option (List Nat)
  | _, [] => none
  | 0, x::xs => if Nat.ble p x then force (x-p) fun y => some (y::xs) else none
  | o+1, x::xs => (take p o xs).map (x :: ·)

def bump (o : Nat) : List Nat → List Nat
  | [] => []
  | x::xs => match o with
    | 0 => (x+1)::xs
    | o+1 => x :: bump o xs

/-- The part counts when the owners `os` get the large parts and units complete the amounts. -/
def tally : List Nat → List Nat → List Nat → Option (List Nat)
  | [], [], xs => some xs
  | p::ps, o::os, xs => match take p o xs with
    | some ys => (tally ps os ys).map (bump o)
    | none => none
  | _, _, _ => none

private theorem take_spec {p o : Nat} {xs ys : List Nat} (h : take p o xs = some ys) :
    ∃ a x b, xs = a ++ (p+x) :: b ∧ ys = a ++ x :: b ∧ a.length = o := by
  induction xs generalizing o ys with
  | nil => cases o <;> simp [take] at h
  | cons y xs ih =>
    cases o with
    | zero =>
      simp only [take, force_eq, Nat.ble_eq] at h
      split at h
      · next le =>
        simp only [Option.some.injEq] at h
        exact ⟨[],y-p,xs,by simp [Nat.add_sub_of_le le],h.symm,rfl⟩
      · simp at h
    | succ o =>
      simp only [take, Option.map_eq_some_iff] at h
      obtain ⟨zs,hz,rfl⟩ := h
      obtain ⟨a,x,b,rfl,rfl,rfl⟩ := ih hz
      exact ⟨y::a,x,b,rfl,rfl,rfl⟩

private theorem bump_at (o k : Nat) (xs : List Nat) (h : o < xs.length) :
    at' (bump o xs) k = at' xs k + if o = k then 1 else 0 := by
  induction xs generalizing o k with
  | nil => simp at h
  | cons x xs ih =>
    cases o with
    | zero => cases k <;> simp [bump, at']
    | succ o =>
      cases k with
      | zero => simp [bump, at']
      | succ k => simpa [bump, at'] using ih o k (by simpa using h)

private theorem tally_length {ps os xs cs : List Nat} (h : tally ps os xs = some cs) :
    cs.length = xs.length := by
  have bl (o : Nat) (xs : List Nat) : (bump o xs).length = xs.length := by
    induction xs generalizing o with
    | nil => simp [bump]
    | cons x xs ih => cases o <;> simp [bump, ih]
  induction ps generalizing os xs cs with
  | nil => cases os <;> simp [tally] at h; rw [h]
  | cons p ps ih =>
    cases os with
    | nil => simp [tally] at h
    | cons o os =>
      simp only [tally] at h
      split at h
      · next ys e =>
        obtain ⟨zs,hz,rfl⟩ := Option.map_eq_some_iff.mp h
        obtain ⟨a,x,b,rfl,rfl,_⟩ := take_spec e
        rw [bl, ih hz]; simp
      · simp at h

theorem tally_sound {ps os xs cs : List Nat} {u : Nat} (h : tally ps os xs = some cs)
    (bal : xs.sum = ps.sum + u) :
    ∃ i, Route (ps ++ List.replicate u 1) xs i ∧ ∀ k, k < xs.length → i.count k = at' cs k := by
  induction ps generalizing os xs cs with
  | nil =>
    cases os with
    | cons => simp [tally] at h
    | nil =>
      simp only [tally, Option.some.injEq] at h
      subst h
      have : u = xs.sum := by simpa using bal.symm
      subst this
      refine ⟨labels 0 xs,by simpa using units_route xs,fun k _ => ?_⟩
      rw [labels_count]; simp [at']
  | cons p ps ih =>
    cases os with
    | nil => simp [tally] at h
    | cons o os =>
      simp only [tally] at h
      split at h
      · next ys e =>
        obtain ⟨zs,hz,rfl⟩ := Option.map_eq_some_iff.mp h
        obtain ⟨a,x,b,rfl,rfl,rfl⟩ := take_spec e
        simp only [List.sum_append, List.sum_cons] at bal
        obtain ⟨i,hi,hc⟩ := ih hz (by simp only [List.sum_append, List.sum_cons]; omega)
        refine ⟨a.length :: i, .give p a x b hi, fun k hk => ?_⟩
        rw [List.count_cons, hc k (by simpa using hk), bump_at _ _ _ (by rw [tally_length hz]; simp)]
        simp
      · simp at h

/-- The number of tickets and the total counts of a weighted list of owners. -/
def totals (ps s : List Nat) : List (Nat × List Nat) → Option (Nat × List Nat)
  | [] => some (0, s.map fun _ => 0)
  | (n,os)::l => match tally ps os s, totals ps s l with
    | some cs, some (m,ts) => some (n+m, List.zipWith (fun c t => n*c+t) cs ts)
    | _, _ => none

private theorem totals_sound {ps s : List Nat} {u : Nat} (bal : s.sum = ps.sum + u)
    {l : List (Nat × List Nat)} {N : Nat} {ts : List Nat} (h : totals ps s l = some (N,ts)) :
    ts.length = s.length ∧ ∃ z : List (Nat × List Nat),
      (∀ q ∈ z, Route (ps ++ List.replicate u 1) s q.2) ∧ (z.map (·.1)).sum = N ∧
      ∀ k, k < s.length → (z.map fun q => q.1 * q.2.count k).sum = at' ts k := by
  induction l generalizing N ts with
  | nil =>
    simp only [totals, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl,rfl⟩ := h
    refine ⟨by simp,[],by simp,rfl,fun k hk => ?_⟩
    simp [at', List.getElem?_eq_getElem hk]
  | cons q l ih =>
    obtain ⟨n,os⟩ := q
    simp only [totals] at h
    split at h
    · next cs m ts' h₁ h₂ =>
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl,rfl⟩ := h
      obtain ⟨lt,z,hz,hs,hc⟩ := ih h₂
      obtain ⟨i,hi,ci⟩ := tally_sound h₁ bal
      have lc := tally_length h₁
      refine ⟨by simp [lt, lc],(n,i)::z,?_,by simp [hs],fun k hk => ?_⟩
      · intro q hq
        rcases List.mem_cons.mp hq with rfl | hq
        · exact hi
        · exact hz q hq
      · rw [List.map_cons, List.sum_cons, hc k hk, ci k hk]
        simp [at', List.getElem?_zipWith, List.getElem?_eq_getElem (show k < cs.length by omega),
          List.getElem?_eq_getElem (show k < ts'.length by omega)]
    · simp at h

/-- Each total count at amount `v` lies between `low[v]` and `low[v]+δ`. -/
def within (low : List Nat) (δ : Nat) : List Nat → List Nat → Bool
  | v::s, t::ts => (match at' low v with | a => Nat.ble a t && Nat.ble t (a+δ)) && within low δ s ts
  | [], [] => true
  | _, _ => false

private theorem within_sound {low s ts : List Nat} {δ : Nat} (h : within low δ s ts = true) :
    ∀ k, k < s.length → at' low (at' s k) ≤ at' ts k ∧ at' ts k ≤ at' low (at' s k) + δ := by
  induction s generalizing ts with
  | nil => simp
  | cons v s ih =>
    cases ts with
    | nil => simp [within] at h
    | cons t ts =>
      simp only [within, Bool.and_eq_true, Nat.ble_eq] at h
      intro k hk
      cases k with
      | zero => simpa [at'] using h.1
      | succ k => simpa [at'] using ih h.2 k (by simpa using hk)

/-- A rule for one multiset: `N` tickets at each demand vector, up to order. -/
structure Tickets where
  e : List Nat
  N : Nat
  δ : Nat
  low : List Nat
  rows : List (List (Nat × List Nat))

def upperCheck (r B d num den : Nat) (t : Tickets) : Bool :=
  Nat.beq t.e.sum d && Nat.ble t.e.length (B-d) && Nat.ble d B && Nat.blt 0 t.N &&
  Nat.ble (den * t.δ) (num * t.N) &&
  along (fun s l => match totals (bigs t.e) s l with
    | some (n,ts) => Nat.beq n t.N && within t.low t.δ s ts
    | none => false) (demands r B) t.rows

theorem upper_sound {r B d num den : Nat} {t : Tickets}
    (check : upperCheck r B d num den t = true) (hden : 0 < den) :
    ∃ (ds : List Nat) (p : Rule F ds r), Counts.positive ds ∧ ds.sum = B ∧ ds.length + d = B ∧
      p.Variation ((num : F) / den) := by
  simp only [upperCheck, Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq, Nat.blt_eq] at check
  obtain ⟨⟨⟨⟨⟨he,hl⟩,hd⟩,hN⟩,hδ⟩,rows⟩ := check
  obtain ⟨pos,tot,len⟩ := shape_spec hl
  have hB : (shape t.e (B-d)).sum = B := by omega
  have pN := cast_pos (F := F).mpr hN
  have big : (bigs t.e).sum + (B-d-t.e.length) = B := by
    have := hB
    simpa [shape, List.sum_replicate_nat] using this
  have draw : ∀ x : List Nat, ∃ z : List (F × List Nat), x.length = r →
      x.sum = (shape t.e (B-d)).sum →
      (∀ q ∈ z, 0 ≤ q.1) ∧ sum z (·.1) = 1 ∧ (∀ q ∈ z, Route (shape t.e (B-d)) x q.2) ∧
      ∀ j, j < r → (at' t.low (at' x j) : F) / t.N ≤ sum z (fun q => q.1 * (q.2.count j : F)) ∧
        sum z (fun q => q.1 * (q.2.count j : F)) ≤ (at' t.low (at' x j) : F) / t.N + (num:F)/den := by
    intro x
    by_cases valid : x.length = r ∧ x.sum = (shape t.e (B-d)).sum
    · obtain ⟨hx,sx⟩ := valid
      obtain ⟨s,hs,perm⟩ := demands_complete hx (sx.trans hB)
      obtain ⟨l,hl⟩ := along_mem rows hs
      have ls := perm.length_eq.symm.trans hx
      split at hl
      · next n ts ht =>
        simp only [Bool.and_eq_true, Nat.beq_eq] at hl
        obtain ⟨rfl,hw⟩ := hl
        obtain ⟨_,z,hz,sz,cz⟩ := totals_sound
          ((perm.sum_nat.symm.trans (sx.trans hB)).trans big.symm) ht
        have hw := within_sound hw
        obtain ⟨o,ho,ex⟩ := perm_relabel perm
        rw [ls] at ho
        have moved : ∀ q : Nat × List Nat, ∃ i', q ∈ z → Route (shape t.e (B-d)) x i' ∧
            ∀ j, j < r → i'.count j = q.2.count (o[j]?.getD 0) := by
          intro q
          by_cases hq : q ∈ z
          · obtain ⟨i',hi',c⟩ := relabel_forth ho ls (hz q hq)
            exact ⟨i',fun _ => ⟨ex ▸ hi',c⟩⟩
          · exact ⟨[],fun h => (hq h).elim⟩
        let mv := fun q => Classical.choose (moved q)
        have hmv := fun q => Classical.choose_spec (moved q)
        refine ⟨z.map fun q => ((q.1:F)/t.N, mv q), fun _ _ => ⟨?_,?_,?_,?_⟩⟩
        · intro q hq
          obtain ⟨q,_,rfl⟩ := List.mem_map.mp hq
          rw [le_div pN]
          have := cast_nonneg (F := F) q.1
          grind
        · rw [sum.map, sum.congr (g := fun q => (q.1:F) * (1/t.N)) fun _ _ => by grind,
            sum.mul_right, sum.cast, sz]
          grind
        · intro _ mem
          obtain ⟨q,hq,rfl⟩ := List.mem_map.mp mem
          exact (hmv q hq).1
        · intro j hj
          have oj : j < o.length := by rw [ho.length_eq, List.length_range]; exact hj
          have ojr : o[j]?.getD 0 < r := by
            rw [List.getElem?_eq_getElem oj, Option.getD_some]
            exact List.mem_range.mp (ho.mem_iff.mp (List.getElem_mem oj))
          have ax : at' x j = at' s (o[j]?.getD 0) := by
            rw [ex]; simp [at', List.getElem?_eq_getElem oj]
          have total : sum (z.map fun q => ((q.1:F)/t.N, mv q)) (fun q => q.1 * (q.2.count j : F)) =
              (at' ts (o[j]?.getD 0) : F) / t.N := by
            rw [sum.map, ← cz _ (by omega), ← sum.cast,
              sum.congr (g := fun q => ((q.1 * q.2.count (o[j]?.getD 0) : Nat) : F) * (1/t.N)), sum.mul_right]
            · grind
            · intro q hq
              rw [show List.count j (mv q) = _ from (hmv q hq).2 j hj, cast_mul]
              grind
          obtain ⟨lo,hi⟩ := hw (o[j]?.getD 0) (by omega)
          rw [total, ax]
          have pd := cast_pos (F := F).mpr hden
          have q₁ := cast_le (F := F).mpr hδ
          rw [cast_mul, cast_mul] at q₁
          have q₂ := cast_le (F := F).mpr lo
          have q₃ := cast_le (F := F).mpr hi
          rw [cast_add] at q₃
          generalize (at' t.low (at' s (o[j]?.getD 0)) : F) = a at *
          generalize (at' ts (o[j]?.getD 0) : F) = b at *
          have fr : (t.δ : F) ≤ t.N * (num/den) := by
            apply le_of_mul pd
            have := mul_div (a := (num:F)) pd
            grind
          have ea := mul_div (a := a) pN
          constructor
          · rw [div_le pN, mul_div pN]; exact q₂
          · rw [div_le pN]; grind
      · simp at hl
    · exact ⟨[],fun a b => (valid ⟨a,b⟩).elim⟩
  let z := fun x => Classical.choose (draw x)
  have hz := fun x => Classical.choose_spec (draw x)
  refine ⟨shape t.e (B-d), Rule.ofList z (fun x a b => (hz x a b).1) (fun x a b => (hz x a b).2.1)
    (fun x a b => (hz x a b).2.2.1), pos, hB, by omega, ?_⟩
  intro x y hx sx hy sy j hj e
  unfold Rule.mean
  rw [Rule.ofList_expect _ _ _ _ hx sx, Rule.ofList_expect _ _ _ _ hy sy]
  have a := ((hz x hx sx).2.2.2 j hj).2
  have b := ((hz y hy sy).2.2.2 j hj).1
  rw [show at' x j = at' y j from e] at a
  grind

end Coordination.Denominations.Minimax

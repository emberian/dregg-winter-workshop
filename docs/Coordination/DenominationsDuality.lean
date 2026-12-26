import Coordination.DenominationsEnumeration

/-! # Lower certificates

For each multiset of parts, weights on the expected counts at a few demand vectors. The
weights at each amount cancel, so their total bounds the variation from below. The check is
a Boolean program on natural numbers, sound for rules with weights in every ordered field. -/
namespace Coordination.Denominations.Minimax
open OrderedField

/-! ## The least weighted count over all assignments -/

/-- All ways to give a part `p`, with the weight of the recipient and the amounts left. -/
def moves (p : Nat) : List Nat → List Nat → List (Nat × List Nat)
  | w::ws, x::xs =>
    let t := (moves p ws xs).map fun q => (q.1, x :: q.2)
    if Nat.ble p x then force (x-p) fun y => (w, y :: xs) :: t else t
  | _, _ => []

def dot : List Nat → List Nat → Nat
  | w::ws, x::xs => w*x + dot ws xs
  | _, _ => 0

/-- Every assignment of the parts, the rest being units, has weighted count at least `c`. -/
def sweep (ws : List Nat) (c : Nat) : List Nat → List Nat → Nat → Bool
  | [], xs, acc => Nat.ble c (acc + dot ws xs)
  | p::ps, xs, acc => (moves p ws xs).all fun q => force (acc + q.1) fun a => sweep ws c ps q.2 a

/-- The sum of the weights of the recipients of the parts. -/
def score (ws i : List Nat) : Nat := (i.map (at' ws)).sum

private theorem dot_shift (ws a b : List Nat) (p x : Nat) (h : a.length < ws.length) :
    dot ws (a ++ (p+x) :: b) = p * at' ws a.length + dot ws (a ++ x :: b) := by
  induction a generalizing ws with
  | nil =>
    cases ws with
    | nil => simp at h
    | cons w ws => simp [dot, at', Nat.mul_add, Nat.mul_comm]; omega
  | cons c a ih =>
    cases ws with
    | nil => simp at h
    | cons w ws =>
      have := ih ws (by simpa using h)
      simp only [List.cons_append, dot, this, at', List.length_cons, List.getElem?_cons_succ]
      omega

private theorem moves_mem (ws a b : List Nat) (p x : Nat) (h : a.length < ws.length) :
    (at' ws a.length, a ++ x :: b) ∈ moves p ws (a ++ (p+x) :: b) := by
  induction a generalizing ws with
  | nil =>
    cases ws with
    | nil => simp at h
    | cons w ws => simp [moves, at']
  | cons c a ih =>
    cases ws with
    | nil => simp at h
    | cons w ws =>
      have := ih ws (by simpa using h)
      have m : (at' (w::ws) (c::a).length, c :: a ++ x :: b) ∈
          (moves p ws (a ++ (p+x) :: b)).map fun q => (q.1, c :: q.2) :=
        List.mem_map.mpr ⟨_,this,by simp [at']⟩
      simp only [List.cons_append, moves, force_eq]
      split
      · exact List.mem_cons_of_mem _ m
      · exact m

theorem sweep_sound {ws ps xs i : List Nat} {c acc u : Nat} (h : sweep ws c ps xs acc = true)
    (len : xs.length = ws.length) (path : Route (ps ++ List.replicate u 1) xs i) :
    c ≤ acc + score ws i := by
  induction ps generalizing xs i acc with
  | nil =>
    simp only [sweep, Nat.ble_eq] at h
    have : dot ws xs = score ws i := by
      clear h
      rw [List.nil_append] at path
      generalize hds : List.replicate u 1 = ds at path
      induction path generalizing u with
      | done xs zero =>
        clear len
        have : ∀ ws : List Nat, dot ws xs = 0 := by
          induction xs with
          | nil => intro ws; cases ws <;> rfl
          | cons x xs ih =>
            rw [List.sum_cons] at zero
            intro ws
            cases ws with
            | nil => rfl
            | cons w ws => rw [dot, ih (by omega), show x = 0 by omega, Nat.mul_zero]
        rw [this]; rfl
      | give d a x b _ ih =>
        cases u with
        | zero => simp at hds
        | succ u =>
          rw [List.replicate_succ, List.cons.injEq] at hds
          obtain ⟨rfl,rfl⟩ := hds
          simp only [List.length_append, List.length_cons] at len
          rw [dot_shift ws a b 1 x (by omega), ih (by simp; omega) rfl]
          simp [score]
    omega
  | cons p ps ih =>
    rw [List.cons_append] at path
    cases path with
    | give _ a x b rest =>
      simp only [List.length_append, List.length_cons] at len
      simp only [sweep, List.all_eq_true, force_eq] at h
      have := ih (h _ (moves_mem ws a b p x (by omega))) (by simp; omega) rest
      simp only [score, List.map_cons, List.sum_cons] at *
      omega

/-! ## Lower certificates -/

/-- Weights at one demand vector `s`: the net weight of position `k` is `w[k] - h`, and every
assignment has weighted count at least `c`. -/
structure Act where
  s : List Nat
  w : List Nat
  h : Nat
  c : Nat

/-- One entry for each position: the amount, the weight and the offset. -/
def Act.items (a : Act) : List (Nat × Nat × Nat) :=
  (a.s.zip a.w).map fun q => (q.1, q.2, a.h)

def totalAt (v : Nat) : List (Nat × Nat × Nat) → Nat × Nat
  | [] => (0,0)
  | (u,w,h)::l => match totalAt v l with
    | (a,b) => if Nat.beq u v then (w+a,h+b) else (a,b)

def excess : List (Nat × Nat × Nat) → Nat
  | [] => 0
  | (_,w,h)::l => (w-h) + excess l

/-- At each amount the net weights cancel, and their positive parts are light enough for
`c` to force a variation of `num/den`. -/
def dualCheck (r B m num den : Nat) (e : List Nat) (acts : List Act) : Bool :=
  let items := acts.flatMap Act.items
  let H := (acts.map (·.h)).sum
  let C := (acts.map (·.c)).sum
  (acts.all fun a => a.s.length == r && a.w.length == r && a.s.sum == B &&
    sweep a.w a.c (bigs e) a.s 0) &&
  ((List.range (B+1)).all fun v => match totalAt v items with | (a,b) => Nat.beq a b) &&
  Nat.blt (m*H) C && Nat.ble (num * excess items + den*(m*H)) (den*C)

variable {F : Type u} [OrderedField F]

private theorem exists_floor {α : Type v} (P : List α) (key : α → Nat) (f : α → F) (ε : F)
    (close : ∀ x ∈ P, ∀ y ∈ P, key x = key y → f x ≤ f y + ε) :
    ∃ low : Nat → F, ∀ x ∈ P, low (key x) ≤ f x ∧ f x ≤ low (key x) + ε := by
  have least : ∀ Q : List α, Q ≠ [] → ∃ x ∈ Q, ∀ y ∈ Q, f x ≤ f y := by
    intro Q
    induction Q with
    | nil => intro h; exact (h rfl).elim
    | cons a Q ih =>
      intro _
      by_cases h : Q = []
      · subst h
        exact ⟨a,by simp,by simp⟩
      · obtain ⟨x,hx,le⟩ := ih h
        rcases le_total (f a) (f x) with g | g
        · refine ⟨a,by simp,fun y hy => ?_⟩
          rcases List.mem_cons.mp hy with rfl | hy
          · exact Std.le_refl _
          · exact Std.le_trans g (le y hy)
        · refine ⟨x,by simp [hx],fun y hy => ?_⟩
          rcases List.mem_cons.mp hy with rfl | hy
          · exact g
          · exact le y hy
  have pick : ∀ v : Nat, ∃ low : F, ∀ x ∈ P, key x = v → low ≤ f x ∧ f x ≤ low + ε := by
    intro v
    by_cases h : P.filter (fun x => key x == v) = []
    · refine ⟨0,fun x hx e => ?_⟩
      have : x ∈ P.filter fun x => key x == v := List.mem_filter.mpr ⟨hx,by simp [e]⟩
      rw [h] at this
      simp at this
    · obtain ⟨y,hy,le⟩ := least _ h
      obtain ⟨hy,ky⟩ := List.mem_filter.mp hy
      refine ⟨f y,fun x hx e => ⟨le x (List.mem_filter.mpr ⟨hx,by simp [e]⟩),?_⟩⟩
      exact close x hx y hy (e.trans (by simpa using ky : key y = v).symm)
  exact ⟨fun v => Classical.choose (pick v),
    fun x hx => Classical.choose_spec (pick (key x)) x hx rfl⟩

private theorem totalAt_sum (v : Nat) (l : List (Nat × Nat × Nat)) :
    ((totalAt v l).1 : F) = sum l (fun q => if q.1 = v then (q.2.1 : F) else 0) ∧
    ((totalAt v l).2 : F) = sum l (fun q => if q.1 = v then (q.2.2 : F) else 0) := by
  induction l with
  | nil => exact ⟨rfl,rfl⟩
  | cons q l ih =>
    obtain ⟨u,w,h⟩ := q
    simp only [totalAt, sum]
    by_cases e : u = v
    · subst e
      simp only [show Nat.beq u u = true by simp, ↓reduceIte, cast_add, ih.1, ih.2, and_self]
    · have : Nat.beq u v = false := by
        rw [← Bool.not_eq_true, Nat.beq_eq]; exact e
      simp only [this, e, Bool.false_eq_true, ↓reduceIte, ih.1, ih.2]
      constructor <;> grind

private theorem excess_sum (l : List (Nat × Nat × Nat)) :
    (excess l : F) = sum l (fun q => ((q.2.1 - q.2.2 : Nat) : F)) := by
  induction l with
  | nil => rfl
  | cons q l ih => simp only [excess, sum, cast_add, ih]

private theorem sum_flatMap {α : Type v} {β : Type w} (l : List α) (g : α → List β) (f : β → F) :
    sum (l.flatMap g) f = sum l fun a => sum (g a) f := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.flatMap_cons, sum.append, ih, sum]

private theorem range_items (s w : List Nat) (r h : Nat) (hs : s.length = r) (hw : w.length = r) :
    (s.zip w).map (fun q => (q.1, q.2, h)) = (List.range r).map fun k => (at' s k, at' w k, h) := by
  apply List.ext_getElem?
  intro k
  by_cases hk : k < r
  · simp [List.getElem?_range hk, at', List.getElem?_eq_getElem (show k < s.length by omega),
      List.getElem?_eq_getElem (show k < w.length by omega), List.zip, List.getElem?_zipWith]
  · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by simp; omega)]

private theorem score_sum (ws i : List Nat) (r h : Nat) (lt : ∀ j ∈ i, j < r) :
    sum (List.range r) (fun k => ((at' ws k : F) - h) * (i.count k : F)) =
      (score ws i : F) - h * i.length := by
  have e := sum.fiber (List.nodup_range (n := r)) i id (fun a ha => List.mem_range.mpr (lt a ha))
    (fun _ => (1:F)) (fun k => (at' ws k : F) - h)
  have c (k : Nat) : (i.count k : F) = sum i fun a => if id a = k then (1:F) else 0 := by
    clear e lt
    induction i with
    | nil => rfl
    | cons a i ih =>
      rw [List.count_cons, cast_add, ih, sum]
      by_cases q : a = k
      · simp only [q, beq_self_eq_true, ↓reduceIte, id, cast_one]; grind
      · simp only [q, beq_iff_eq, ↓reduceIte, id, cast_zero]; grind
  refine Eq.trans (sum.congr fun k _ => ?_) (e.trans ?_)
  · rw [c k]; grind
  · rw [sum.congr (g := fun a => (at' ws a : F) - h) fun a _ => by simp only [id]; grind, sum.sub,
      sum.const, sum.cast]
    unfold score
    grind

/-- Weak duality for one multiset of parts and every rule with weights in `F`. -/
theorem dual_sound {r B m num den : Nat} {e : List Nat} {acts : List Act} {ds : List Nat}
    {p : Rule F ds r} {ε : F} (check : dualCheck r B m num den e acts = true)
    (hden : 0 < den) (hB : ds.sum = B) (hm : ds.length = m) (perm : ds.Perm (shape e m))
    (h : p.Variation ε) : (num : F) / den ≤ ε := by
  simp only [dualCheck, Bool.and_eq_true, List.all_eq_true, beq_iff_eq, Nat.beq_eq, Nat.blt_eq,
    Nat.ble_eq, List.mem_range] at check
  obtain ⟨⟨⟨valid,balance⟩,positive⟩,final⟩ := check
  let P : List (Act × Nat) := acts.flatMap fun a => (List.range r).map fun k => (a,k)
  have mem : ∀ q ∈ P, q.1 ∈ acts ∧ q.2 < r := by
    intro q hq
    obtain ⟨a,ha,hq⟩ := List.mem_flatMap.mp hq
    obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hq
    exact ⟨ha,List.mem_range.mp hk⟩
  have over (f : Act → Nat → F) : sum P (fun q => f q.1 q.2) =
      sum acts fun a => sum (List.range r) fun k => f a k := by
    rw [sum_flatMap]
    exact sum.congr fun a _ => sum.map ..
  have entries : acts.flatMap Act.items = P.map fun q => (at' q.1.s q.2, at' q.1.w q.2, q.1.h) := by
    rw [List.map_flatMap]
    have : ∀ l : List Act, (∀ a ∈ l, a ∈ acts) → l.flatMap Act.items =
        l.flatMap fun a => ((List.range r).map fun k => (a,k)).map
          fun q => (at' q.1.s q.2, at' q.1.w q.2, q.1.h) := by
      intro l
      induction l with
      | nil => intro _; rfl
      | cons a l ih =>
        intro sub
        have v := (valid a (sub a (by simp))).1.1
        rw [List.flatMap_cons, List.flatMap_cons, ih fun b hb => sub b (by simp [hb]), Act.items,
          range_items _ _ r _ v.1 v.2, List.map_map]
        rfl
    exact this acts fun _ h => h
  obtain ⟨low,hlow⟩ := exists_floor P (fun q => at' q.1.s q.2) (fun q => p.average q.1.s q.2) ε (by
    intro x hx y hy same
    obtain ⟨ax,kx⟩ := mem x hx
    obtain ⟨ay,ky⟩ := mem y hy
    have vx := (valid _ ax).1
    have vy := (valid _ ay).1
    exact Rule.average_close h _ _ vx.1.1 (vx.2.trans hB.symm) vy.1.1 (vy.2.trans hB.symm) _ _ kx ky same)
  have forced : sum acts (fun a => (a.c : F) - a.h * m) ≤
      sum P fun q => ((at' q.1.w q.2 : F) - q.1.h) * p.average q.1.s q.2 := by
    rw [over fun a k => ((at' a.w k : F) - a.h) * p.average a.s k]
    apply sum.le
    intro a ha
    obtain ⟨⟨⟨hs,hw⟩,bs⟩,sw⟩ := valid a ha
    apply p.average_bound _ hs (bs.trans hB.symm)
    intro i hi
    obtain ⟨i',hi',pi⟩ := hi.reorder perm
    have low := sweep_sound sw (hs.trans hw.symm) hi'
    have same : score a.w i' = score a.w i := (pi.map _).sum_nat
    rw [score_sum a.w i r a.h fun j hj => hs ▸ (route_iff.mp hi).2.1 j hj, hi.conservation.2, hm]
    have : (a.c : F) ≤ score a.w i := cast_le.mpr (by omega)
    grind
  have cancel : sum P (fun q => ((at' q.1.w q.2 : F) - q.1.h) * low (at' q.1.s q.2)) = 0 := by
    have fib := sum.fiber (List.nodup_range (n := B+1)) P (fun q => at' q.1.s q.2) (by
      intro q hq
      obtain ⟨aq,kq⟩ := mem q hq
      have v := (valid _ aq).1
      have : at' q.1.s q.2 ≤ q.1.s.sum := by
        unfold at'
        rw [List.getElem?_eq_getElem (by omega), Option.getD_some]
        exact le_sum (List.getElem_mem _)
      rw [List.mem_range]; omega) (fun q => (at' q.1.w q.2 : F) - q.1.h) low
    rw [← fib, sum.congr (g := fun _ => 0), sum.zero]
    intro v hv
    have b := balance v (List.mem_range.mp hv)
    have t := totalAt_sum (F := F) v (acts.flatMap Act.items)
    rw [b, entries, sum.map, sum.map] at t
    have : sum P (fun q => if at' q.1.s q.2 = v then (at' q.1.w q.2 : F) - q.1.h else 0) = 0 := by
      rw [sum.congr (g := fun q => (if at' q.1.s q.2 = v then (at' q.1.w q.2 : F) else 0) -
        if at' q.1.s q.2 = v then (q.1.h : F) else 0) fun _ _ => by split <;> grind, sum.sub]
      grind
    rw [this]; grind
  have light : sum P (fun q => ((at' q.1.w q.2 : F) - q.1.h) * p.average q.1.s q.2) ≤
      ε * (excess (acts.flatMap Act.items) : F) := by
    have le := sum.le (l := P)
      (f := fun q => ((at' q.1.w q.2 : F) - q.1.h) * p.average q.1.s q.2)
      (g := fun q => ((at' q.1.w q.2 : F) - q.1.h) * low (at' q.1.s q.2) +
        ε * ((at' q.1.w q.2 - q.1.h : Nat) : F)) (by
      intro q hq
      obtain ⟨l,u⟩ := hlow q hq
      generalize p.average q.1.s q.2 = a at *
      generalize low (at' q.1.s q.2) = b at *
      generalize at' q.1.w q.2 = w
      generalize q.1.h = h
      rcases Nat.le_total h w with g | g
      · rw [cast_sub g]
        have := cast_le (F := F).mpr g
        have := mul_le u (show (0:F) ≤ w - h by grind)
        grind
      · rw [Nat.sub_eq_zero_of_le g, cast_zero]
        have := cast_le (F := F).mpr g
        have := mul_le l (show (0:F) ≤ h - w by grind)
        grind)
    rw [sum.add, cancel, sum.mul] at le
    rw [excess_sum, entries, sum.map]
    grind
  have gain : sum acts (fun a => (a.c : F) - a.h * m) =
      ((acts.map (·.c)).sum : Nat) - ((acts.map (·.h)).sum : Nat) * (m : F) := by
    rw [sum.sub, sum.mul_right, sum.cast, sum.cast]
  rw [gain] at forced
  have total := Std.le_trans forced light
  have pos' := cast_lt (F := F).mpr positive
  have final' := cast_le (F := F).mpr final
  rw [cast_add, cast_mul, cast_mul, cast_mul, cast_mul] at final'
  rw [cast_mul] at pos'
  have pd := cast_pos (F := F).mpr hden
  have nx := cast_nonneg (F := F) (excess (acts.flatMap Act.items))
  generalize (excess (acts.flatMap Act.items) : F) = X at *
  generalize (((acts.map (·.c)).sum : Nat) : F) = C at *
  generalize (((acts.map (·.h)).sum : Nat) : F) = H at *
  have hX : 0 < X := by
    apply Classical.byContradiction
    intro no
    have : X = 0 := by grind
    rw [this] at total
    grind
  rw [div_le pd]
  apply le_of_mul hX
  have := mul_le total (Std.le_of_lt pd)
  grind

/-- The multisets of `m` positive parts with sum `m+d`, given by their excesses. -/
def excesses (m d : Nat) : List (List Nat) := splits d m d

/-- One lower certificate for each multiset of `B-d` positive parts with sum `B`. A multiset
that cannot pay some demand vector has a certificate that no rule exists. -/
def lowerCheck (r B d num den : Nat) (certs : List (List Act)) : Bool :=
  along (dualCheck r B (B-d) num den) (excesses (B-d) d) certs

theorem lower_sound {r B d num den : Nat} {certs : List (List Act)}
    (check : lowerCheck r B d num den certs = true) (hden : 0 < den)
    {ds : List Nat} {p : Rule F ds r} {ε : F} (pos : Counts.positive ds) (hB : ds.sum = B)
    (hd : ds.length + d = B) (h : p.Variation ε) : (num : F) / den ≤ ε := by
  obtain ⟨e,he,le,perm⟩ := shape_complete pos (hd.trans hB.symm)
  have hm : ds.length = B-d := by omega
  obtain ⟨acts,ha⟩ := along_mem check (a := e) (hm ▸ he)
  exact dual_sound ha hden hB hm (hm ▸ perm) h

end Coordination.Denominations.Minimax
